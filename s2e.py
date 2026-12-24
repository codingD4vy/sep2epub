#!/usr/bin/env python3
"""
sep2epub.py — convert a Stanford Encyclopedia of Philosophy entry into a
clean, valid EPUB 3 with native MathML (or SVG) math, working internal
links, embedded images, popup-footnote-ready notes, and full metadata.

Usage:
    python3 sep2epub.py INPUT [-o OUTPUT.epub] [options]

INPUT may be:
    * the URL of a live SEP entry, e.g.
      https://plato.stanford.edu/entries/logic-algebraic-propositional/
      (images and supplementary pages are downloaded automatically), or
    * a single .html file (the entry page), or
    * a .zip of the whole entry directory (includes images, notes.html and
      other supplements), or
    * a directory containing the entry, or
    * a .txt file listing one URL (or path) per line — every entry is
      converted in turn into out/ (blank lines and '#' comments are ignored).

Options:
    --svg                           render math as self-contained SVG
                                    (default is native MathML)
    --mf                            embed the Latin Modern (Computer Modern)
                                    math font for MathML, subset to just the
                                    glyphs this entry uses (incompatible
                                    with --svg)
    --no-cover                      skip generated cover image
    --title TITLE                   override the entry title
    --debug-dir DIR                 dump intermediate files for inspection

Requires: beautifulsoup4, html5lib, lxml, fonttools + brotli (for the --mf
math-font subset), Pillow (for the cover), and Node.js for the math pass.
A self-contained tex2math.bundle.js ships alongside, so no 'npm install' is
needed to run — only Node itself.
"""

import argparse
import colorsys
import datetime
import html as htmlmod
import mimetypes
import os
import posixpath
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import urllib.request
import uuid
import zipfile
from pathlib import Path
from urllib.parse import urljoin, urlparse, unquote

from bs4 import BeautifulSoup, Comment, NavigableString, Tag
import html5lib
from lxml import etree

XHTML = "http://www.w3.org/1999/xhtml"
EPUB = "http://www.idpf.org/2007/ops"
MATHML = "http://www.w3.org/1998/Math/MathML"
SVGNS = "http://www.w3.org/2000/svg"
OPFNS = "http://www.idpf.org/2007/opf"
DC = "http://purl.org/dc/elements/1.1/"
NCXNS = "http://www.daisy.org/z3986/2005/ncx/"
MM = f"{{{MATHML}}}"            # lxml qualified-tag prefix for MathML

SCRIPT_DIR = Path(__file__).resolve().parent
# Prefer the self-contained bundle (no node_modules / npm install needed);
# fall back to the source script + node_modules if the bundle is absent.
TEX2MATH_BUNDLE = SCRIPT_DIR / "tex2math.bundle.js"
TEX2MATH = SCRIPT_DIR / "tex2math.js"

# Optional embedded math font (--mf): Latin Modern Math is Computer
# Modern as an OpenType math font, so MathML renders in the classic LaTeX look.
MATHFONT_PATH = SCRIPT_DIR / "assets" / "fonts" / "latinmodern-math.woff2"
MATHFONT_EPUB_NAME = "latinmodern-math.woff2"
# Comprehensive fallback for the few symbols no Computer Modern font has
# (e.g. the strict-implication fish-hook U+297D): we subset just those glyphs
# out of STIX Two Math and embed them, so --mf stays self-contained.
MATHFALLBACK_PATH = SCRIPT_DIR / "assets" / "fonts" / "STIXTwoMath-Regular.woff2"
MATHFALLBACK_EPUB_NAME = "stixtwomath-fallback.woff2"
MATHFALLBACK_FAMILY = "sep2epub-mathfallback"


def _mathfont_css(have_fallback):
    """The @font-face + font-family CSS for --mf. When `have_fallback` is set,
    the embedded STIX subset is chained right after Latin Modern so a glyph
    Computer Modern lacks renders from it instead of the body font; named
    system math fonts then back that up if even STIX lacks the glyph."""
    css = ('\n@font-face { font-family: "Latin Modern Math"; '
           'src: url("../fonts/latinmodern-math.woff2") format("woff2"); }\n')
    chain = '"Latin Modern Math"'
    if have_fallback:
        css += ('@font-face { font-family: "%s"; '
                'src: url("../fonts/%s") format("woff2"); }\n'
                % (MATHFALLBACK_FAMILY, MATHFALLBACK_EPUB_NAME))
        chain += ', "%s"' % MATHFALLBACK_FAMILY
    chain += (', "STIX Two Math", "Cambria Math", "XITS Math", '
              '"DejaVu Math TeX Gyre", math')
    return css + "math { font-family: %s; }\n" % chain

MATH_RE = re.compile(r"\\\(|\\\[|\\begin\{|\$\$")
NCNAME_BAD_RE = re.compile(r"[^A-Za-z0-9_.\-]")
# hrefs with these schemes are left alone; any other "scheme" in an SEP link
# is a relative path that happens to contain a colon
URL_SCHEMES = {"http", "https", "mailto", "ftp", "tel", "urn", "data", "doi",
               "sms", "file", "news", "irc", "gopher"}
XLINK = "http://www.w3.org/1999/xlink"

DEFAULT_CSS = """\
/* sep2epub default stylesheet */
body { line-height: 1.45; margin: 0 0.25em; }
h1, h2, h3, h4, h5 { line-height: 1.25; margin: 1.2em 0 0.6em 0; }
h1 { font-size: 1.5em; }
h2 { font-size: 1.25em; }
h3 { font-size: 1.1em; }
p { margin: 0.55em 0; }
.pubinfo, #pubinfo { font-style: italic; margin: 0.8em 0 1.2em 0; }
blockquote { margin: 0.8em 1.4em; }
/* Tables & figures: taken from SEP's own entry.css so every ruling/alignment
   class renders as on the website. Only change: their hard-coded `black`
   borders become `currentColor`, so rules stay visible in a dark reader. */
table { border-collapse: collapse; margin: 1em 0; }
td, th { padding: 0.15em 0.5em; vertical-align: top; }
table th { font-weight: normal; }
img { max-width: 100%; }
figcaption, .figlabel { font-size: 0.9em; }
.center { text-align: center; }
.indent { margin-left: 1em; }
.centered { margin-left: auto; margin-right: auto; }
/* figures */
div.figure { margin: 0 auto; width: 85%; }
div.figure img { margin: 0 auto; display: block; }
div.figure img.left { margin: 0 0; display: block; }
div.figure table { margin: 0 auto; }
div.figure p { font-size: 85%; line-height: 1.2em; }
div.inner-fig { display: inline-block; vertical-align: top; }
figure { text-align: center; margin: 1em auto; }
/* cell padding / vertical & horizontal alignment helpers */
.fixed { table-layout: fixed; }
.cellpad-small td, .cellpad-small th { padding: 0.3em; }
.cellpad-small-dense td, .cellpad-small-dense th { padding-left: 0.3em; padding-right: 0.3em; }
.cellpad-med td, .cellpad-med th { padding: 0.5em; }
.cellpad-med-dense td, .cellpad-med-dense th { padding-left: 0.5em; padding-right: 0.5em; }
.vert-top td, .vert-top th, .align-top td, .align-top th { vertical-align: top; }
.vert-mid td, .vert-mid th { vertical-align: middle; }
.vert-bot td, .vert-bot th { vertical-align: bottom; }
.cell-center td, .cell-center th, .centercell td, .centercell th { text-align: center; }
.cell-left td, .cell-left th, .leftcell td, .leftcell th { text-align: left; }
.cell-right td, .cell-right th { text-align: right; }
table.cell-rl { text-align: left; }
table.cell-rl tr th:first-child, table.cell-rl tr td:first-child { text-align: right; }
.normalth th { font-weight: 600; text-align: center; padding-left: 5px; padding-right: 5px; }
td.enum { text-align: right; vertical-align: top; width: 2.5em; }
/* table rules (borders) */
table.frame { border-collapse: collapse; border: 1px solid currentColor; }
table.all-rules { border-collapse: collapse; }
table.all-rules td, table.all-rules th { border: 1px solid currentColor; }
table.grayborder, table.grayborder tr, table.grayborder th, table.grayborder td { border-color: gray; }
table.no-rules { border: hidden; }
table.no-rules td, table.no-rules th { border-left: hidden; border-right: hidden; }
table.no-rules tr:first-child td, table.no-rules tr:first-child th { border-bottom: hidden; }
table.hrules, table.two-hrules { border-collapse: collapse;
    border-top: 2px solid currentColor; border-bottom: 2px solid currentColor; }
table.hrules tr:first-child td, table.hrules tr:first-child th { border-bottom: 1px solid currentColor; }
table.hrulesTH { border-collapse: collapse;
    border-top: 2px solid currentColor; border-bottom: 2px solid currentColor; }
table.hrulesTH tr:first-child td { border-top: 1px solid currentColor; }
table.inner-rules { border-collapse: collapse; }
table.inner-rules td, table.inner-rules th { border-top: 1px solid currentColor; border-left: 1px solid currentColor; }
table.inner-rules tr:first-child td, table.inner-rules tr:first-child th { border-top: none; }
table.inner-rules tr th:first-child, table.inner-rules tr td:first-child { border-left: none; }
table.inner-box { border-collapse: collapse; }
table.inner-box td, table.inner-box th { border: 1px solid currentColor; }
table.inner-box tr:first-child td, table.inner-box tr:first-child th { border: none; }
table.inner-box tr th:first-child, table.inner-box tr td:first-child { border: none; }
table.inner-boxTH { border-collapse: collapse; }
table.inner-boxTH tbody td { border: 1px solid currentColor; }
table.topbottom-rules { border-top: 1px solid currentColor; border-bottom: 1px solid currentColor; }
table.two-rules { border-collapse: collapse; }
table.two-rules tr:first-child td, table.two-rules tr:first-child th { border-bottom: 1px solid currentColor; }
table.two-rules tr th:first-child, table.two-rules tr td:first-child { border-right: 1px solid currentColor; }
table.two-rulesTH { border-collapse: collapse; }
.two-rulesTH thead tr:last-child th, .two-rulesTH thead tr:last-child td { border-bottom: 1px solid currentColor; }
.two-rulesTH colgroup.colhead { border-right: 1px solid currentColor; }
table.head-rules { border-collapse: collapse; }
table.head-rules tr:first-child th, table.head-rules tr:first-child td { border-top: 1px solid currentColor; }
table.head-rules tr:last-child td { border-bottom: 1px solid currentColor; }
table.firstcol-rule { border-collapse: collapse; }
table.firstcol-rule tr th:first-child, table.firstcol-rule tr td:first-child { border-right: 1px solid currentColor; }
table.striped tbody tr:nth-child(odd) { background-color: #ECDADA; }
tr.top td, tr.top th { border-top: thin solid currentColor; }
/* captions */
table.shortcap caption { caption-side: bottom; margin: 0 auto; font-size: 85%; font-variant: small-caps; }
table.shortcap-plain caption { caption-side: bottom; margin: 0 auto; }
/* special tables */
table.smalltable { font-size: 9pt; line-height: 1.2em; }
table.display { border-collapse: collapse; }
table.display tr { vertical-align: baseline; }
table.display td.label { width: 4em; text-align: right; }
table.fraction { text-align: center; vertical-align: middle; margin: 0.5em 0; line-height: 2em; }
table.fraction td { text-align: center; border-spacing: 0; padding: 0; }
table.fraction td.numerator { line-height: 1em; }
table.fraction td.denominator { border-top: solid 1px currentColor; line-height: 1.4em; }
table.syl { vertical-align: middle; }
table.syl td { border-spacing: 0; padding: 0; }
table.operator { border-collapse: collapse; line-height: 100%; }
table.operator td { border: 1px solid currentColor; padding: 5px; vertical-align: top; }
table.operator th { padding: 5px; }
table.numbered { margin-left: 2em; line-height: 150%; }
td.lbrak { border: 1px solid currentColor; border-right: none; }
td.rbrak { border: 1px solid currentColor; border-left: none; }
sup, sub { line-height: 1; }
math { font-size: 1em; }
/* Inline math flows with the text: never a scroll box, and never clipping the
   italic side-bearing of a lone letter. (Readers tend to make every <math>
   horizontally scrollable by default, which lets you "scroll" a single letter
   and shaves the right edge off a bare italic "R".) */
math:not([display="block"]) { overflow: visible; }
/* MathML Core renderers ignore columnalign (and degrade text-align on <mtd>
   to start), so LaTeX's right/left-aligned rows — align* / gather-style
   blocks whose rows are a single cell — come out centred instead of sharing
   an edge (e.g. SEP's right-aligned rule lists). The converter marks such
   cells with these classes; flex pushes the row's single mrow to the proper
   edge while the cell still spans the full column, and baseline keeps
   mixed-height rows sitting on the line. */
mtd.sep-cell-right,
mtd.sep-col-right  { display: flex; align-items: baseline;
                     justify-content: flex-end; }
mtd.sep-cell-left  { display: flex; align-items: baseline;
                     justify-content: flex-start; }
/* Same problem in a table that has multi-column rows — "lhs & = rhs" align
   blocks, whose columnalign is "right left", where losing it costs the
   shared '=' edge. A flex cell there is only half usable: it is no longer a
   table cell, so the engine wraps it in an anonymous one — fine on its own,
   but two flex cells side by side land in a *single* anonymous cell and
   overlap. So only the right column is flexed (the converter checks that no
   two flexed cells end up adjacent), and left columns take the alignment
   MathML Core does honour: any text-align on a cell gives start. */
mtd.sep-col-left  { text-align: left; }
/* Display equations never carry overflow themselves — the converter puts
   each in a span.sep-eqbody scroll box (below) instead, so a reader that
   adds its own scroller around display math (Readest) sees the overflow
   and takes over, rather than finding a box that "fits" because the math
   hid its own overflow behind a hidden scrollbar. */
math[display="block"] { margin: 0.7em 0; }
/* Table rules (an array's \\hline / |) and menclose, which MathML Core
   renderers don't draw: the converter turns them into these classes. */
mtd.sep-bl-solid  { border-left: 1px solid currentColor; }
mtd.sep-bl-dashed { border-left: 1px dashed currentColor; }
mtd.sep-bt-solid  { border-top: 1px solid currentColor; }
mtd.sep-bt-dashed { border-top: 1px dashed currentColor; }
mtable.sep-frame-solid  { border: 1px solid currentColor; }
mtable.sep-frame-dashed { border: 1px dashed currentColor; }
.sep-enc-box, .sep-enc-roundedbox { border: 1px solid currentColor;
                                    padding: 0.15em 0.25em; }
.sep-enc-roundedbox { border-radius: 0.4em; }
.sep-enc-circle { border: 1px solid currentColor; border-radius: 50%;
                  padding: 0.15em 0.3em; }
.sep-enc-left   { border-left: 1px solid currentColor; padding-left: 0.2em; }
.sep-enc-right  { border-right: 1px solid currentColor; padding-right: 0.2em; }
.sep-enc-top    { border-top: 1px solid currentColor; padding-top: 0.15em; }
.sep-enc-bottom { border-bottom: 1px solid currentColor; padding-bottom: 0.15em; }
.sep-enc-nopad  { padding: 0; }
.sep-enc-updiagonalstrike { background: linear-gradient(to top right,
    transparent calc(50% - 0.5px), currentColor calc(50% - 0.5px),
    currentColor calc(50% + 0.5px), transparent calc(50% + 0.5px)); }
.sep-enc-downdiagonalstrike { background: linear-gradient(to bottom right,
    transparent calc(50% - 0.5px), currentColor calc(50% - 0.5px),
    currentColor calc(50% + 0.5px), transparent calc(50% + 0.5px)); }
.sep-enc-horizontalstrike { background: linear-gradient(to bottom,
    transparent calc(50% - 0.5px), currentColor calc(50% - 0.5px),
    currentColor calc(50% + 0.5px), transparent calc(50% + 0.5px)); }
.sep-enc-verticalstrike { background: linear-gradient(to right,
    transparent calc(50% - 0.5px), currentColor calc(50% - 0.5px),
    currentColor calc(50% + 0.5px), transparent calc(50% + 0.5px)); }
/* mathvariant is ignored by MathML Core renderers. Letters and digits are
   rewritten to the matching Unicode math alphabet by the converter; what
   remains styled is punctuation and operators (a bold "(" or "–", a
   monospace "@"), which CSS can do. */
math [mathvariant="bold"], math [mathvariant="bold-italic"],
math [mathvariant="bold-fraktur"], math [mathvariant="bold-script"],
math [mathvariant="bold-sans-serif"], math [mathvariant="sans-serif-bold-italic"]
  { font-weight: bold; }
math [mathvariant="italic"], math [mathvariant="bold-italic"],
math [mathvariant="sans-serif-italic"], math [mathvariant="sans-serif-bold-italic"]
  { font-style: italic; }
math [mathvariant="monospace"] { font-family: monospace; }
math [mathvariant="sans-serif"], math [mathvariant="bold-sans-serif"],
math [mathvariant="sans-serif-italic"], math [mathvariant="sans-serif-bold-italic"]
  { font-family: sans-serif; }
/* Scroll body for the centred multi-line equations: the inner box shrink-
   wraps the equation and is centred with margin:auto when it fits, but the
   body scrolls from the left (using the full text width) when it doesn't, so
   a wide equation is never clipped short of the text. Any equation number
   sits outside the body, in the wrapper's reserved padding. */
span.sep-eqbody { display: block; max-width: 100%;
                  overflow-x: auto; overflow-y: hidden; }
span.sep-eqinner { display: block; margin: 0 auto;
                   width: -moz-fit-content; width: fit-content; }
span.sep-math-display { max-width: 100%; }
/* an SVG equation wider than a phone column scrolls instead of being
   clipped (overflow-y follows along, so narrow ones stay fully visible) */
span.sep-math-display.sep-scroll { overflow: auto; padding-bottom: 0.3ex; }

span.sc { font-variant:small-caps; }
em.sc { font-style:normal; font-variant:small-caps; }

/* Inline math is an atomic inline box, so engines offer a line break on
   either side of it even mid-token: a label like "(*1)" written as
   "(" + math + "1)" can come apart as "(*" / "1)", and a formula can be
   split from the comma that follows it. The converter glues the few
   characters that sit against inline math into one of these spans, so the
   only breaks it removes are ones that would split a token. */
span.sep-nobr { white-space: nowrap; }
/* Let math SVGs paint outside their computed viewBox: the liteAdaptor's box
   can come up short for tall proof trees (assumption dots / stacked steps),
   clipping whole sub-trees. MathJax's own stylesheet sets this on its SVGs,
   but it lives in the injected <style> we drop. (overflow-x:auto here would
   force overflow-y:auto and re-clip, so the wrapper must not clip either.) */
span.sep-math-display svg, span.sep-math-inline svg { overflow: visible; }
/* SVG math (e.g. bussproofs proof trees, mtable rules): MathJax draws the
   inference bars / table rules as <line>/<rect> whose stroke-width comes from
   a <style> block it injects outside our chapter sections — which we drop. So
   without these the lines render as invisible hairlines. (Stroke colour is
   inherited as currentColor; we set it too, for safety.) */
g[data-mml-node="mtable"] > line[data-line], svg[data-table] > g > line[data-line],
g[data-mml-node="mtable"] > rect[data-frame], svg[data-table] > g > rect[data-frame]
  { stroke: currentColor; stroke-width: 70px; fill: none; }
g[data-mml-node="mtable"] > .mjx-dashed, svg[data-table] > g > .mjx-dashed
  { stroke-dasharray: 140; }
g[data-mml-node="mtable"] > .mjx-dotted, svg[data-table] > g > .mjx-dotted
  { stroke-linecap: round; stroke-dasharray: 0, 140; }
g[data-mml-node="mtable"] > g > svg { overflow: visible; }
mtd.sep-eqlabel { padding-left: 2em; padding-right: 2em; }
span.sep-eqline { display: block; position: relative; text-align: center;
                  margin: 0.8em 0; }
/* reserve room for the tag on its own side only, so the equation still
   reaches the text edge on the other side instead of being clipped early */
span.sep-eqline-left  { padding-left: 3em; }
span.sep-eqline-right { padding-right: 3em; }
span.sep-eqtag { position: absolute; top: 50%;
                 transform: translateY(-50%); }
span.sep-eqtag-left  { left: 0; }
span.sep-eqtag-right { right: 0; }
/* multi-line equations: the block is centred on the page (like LaTeX align),
   while its rows keep their internal left alignment as one joined grid; any
   explicit tag is lifted into a column pinned to the right (or left) margin */
span.sep-eqalign { display: block; position: relative; margin: 0.9em 0; }
span.sep-eqalign-num { padding: 0 2.8em; }   /* reserve room for a margin tag */
span.sep-eqnums { position: absolute; top: 0; bottom: 0; right: 0;
                  display: flex; flex-direction: column;
                  justify-content: space-around; align-items: flex-end; }
span.sep-eqalign-left span.sep-eqnums { right: auto; left: 0;
                                        align-items: flex-start; }
span.sep-eqnum { white-space: nowrap; }
/* NB: never override 'display' on <math> — engines drop out of math
   layout and stack the children vertically */
math.sep-eqmath { margin: 0; }
hr { border: none; border-top: 1px solid #888; margin: 1.5em 10%; }
#bibliography li, .bib li { margin-bottom: 0.45em; }
ul.hanging { list-style: none; padding-left: 0; }
ul.hanging li, .hanging { text-indent: -1.2em; margin-left: 1.2em; }
/* SEP "tagged" lists (labeled axiom/equation lists): the label sits in a
   left column and the content beside it. Grid, NOT floated dt: pairing a
   float with its dd needs the float's height to exactly track the flow —
   paginated viewers (Calibre's columns-based one) first stacked the label
   floats sideways into a staircase, and with clear:left their label lines
   are taller than the formula lines, so the two columns drift apart and
   desync down the list. Grid puts each dt/dd pair in a real row, so
   labels can never stray from their formulas. A consecutive dd (a
   continuation formula) gets its own row with an empty label cell, and an
   engine with no grid degrades to the default stacked-dl look.
   With no tagNem class SEP sets no width at all: the dt just floats into
   the browser's default 40px dd indent, so the label column is 2.5em by
   default here. (Without that minimum the grid's max-content column hugs
   the label and the text starts flush against it.) The dt padding only
   ever shows when a label is wider than its column, where SEP itself
   would run the label into the text. */
dl.sentag { padding: 0; display: grid;
            grid-template-columns: minmax(2.5em, max-content) 1fr;
            align-items: baseline; }
dl.sentag dl.sentag { margin: 0; }   /* nested sentag keeps its own grid */
dl.sentag > dt { grid-column: 1; padding-right: 0.35em; }
dl.sentag > dd { grid-column: 2; padding: 0; margin: 0; }
/* the tagNem class fixes the minimum label-column width */
dl.tag1em  { grid-template-columns: minmax(1em, max-content) 1fr; }
dl.tag15em { grid-template-columns: minmax(1.5em, max-content) 1fr; }
dl.tag2em  { grid-template-columns: minmax(2em, max-content) 1fr; }
dl.tag25em { grid-template-columns: minmax(2.5em, max-content) 1fr; }
dl.tag3em  { grid-template-columns: minmax(3em, max-content) 1fr; }
dl.tag35em { grid-template-columns: minmax(3.5em, max-content) 1fr; }
dl.tag4em  { grid-template-columns: minmax(4em, max-content) 1fr; }
dl.tag5em  { grid-template-columns: minmax(5em, max-content) 1fr; }
dl.tag6em  { grid-template-columns: minmax(6em, max-content) 1fr; }
dl.tag7em  { grid-template-columns: minmax(7em, max-content) 1fr; }
dl.tag8em  { grid-template-columns: minmax(8em, max-content) 1fr; }
dl.tag35pct { grid-template-columns: minmax(35%, max-content) 1fr; }
dl.tag3em-right { grid-template-columns: minmax(2.5em, max-content) 1fr;
                  column-gap: 0.5em; }
/* right-aligned labels sit against the column edge — the padding above
   would push them back off it, and these already carry their own gap */
dl.tag3em-right > dt { text-align: right; padding-right: 0; }
dl.tagright > dt { text-align: right; padding-right: 0; }
/* ul-based variant (table layout) used by some entries */
ul.sentag { display: table; table-layout: fixed; list-style: none;
            padding-left: 0; width: 100%; }
ul.sentag li { display: table-row; }
.sentag span.tag, .sentag span.subtag, .sentag span.sen, .sentag span.subsen {
    display: table-cell; text-align: left; vertical-align: top; }
ul.tag2em span.tag { width: 2em; }
ul.tag3em span.tag { width: 3em; }
ul.tag4em span.tag { width: 4em; }
ul.tag6em span.tag { width: 6em; }
ul.subtag2em span.subtag { width: 2em; }
ul.subtag3em span.subtag { width: 3em; }
ul.subtag15em span.subtag { width: 1.5em; }
ul.subtag08em span.subtag { width: 0.8em; }
/* Title page */
.sep-titlepage { text-align: center; margin-top: 14%; }
.sep-titlepage h1 { font-size: 1.8em; margin-bottom: 0.3em; }
.sep-titlepage .byline { font-size: 1.15em; margin: 1em 0; }
.sep-titlepage .sepname { font-variant: small-caps; letter-spacing: 0.06em;
                          margin-top: 3em; }
.sep-titlepage .pubinfo { margin-top: 2em; }
.sep-colophon { font-size: 0.92em; }
"""

# ----------------------------------------------------------------------------


def log(msg):
    print(msg, file=sys.stderr)


warnings_list = []


def warn(msg):
    warnings_list.append(msg)
    log("WARNING: " + msg)


class ConversionError(RuntimeError):
    """A per-entry failure: aborts this conversion, but lets a batch run
    record it and continue with the remaining entries."""


_temp_files = []


def _mktemp(suffix):
    """A writable temp-file path, registered so convert_entry deletes it once
    the EPUB is written (mkstemp's fd is closed right away — callers only
    need the path)."""
    fd, name = tempfile.mkstemp(suffix=suffix)
    os.close(fd)
    p = Path(name)
    _temp_files.append(p)
    return p


def slugify(s, maxlen=40):
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode()
    s = re.sub(r"[^A-Za-z0-9]+", "-", s).strip("-").lower()
    return (s[:maxlen].rstrip("-")) or "x"


def normalize_author(name):
    if ',' in name:
        last, rest = name.split(',', 1)
        return f"{rest.strip()} {last.strip()}"
    return name


def safe_filename(s, maxlen=150):
    s = re.sub(r'[<>:"/\\|?*\x00-\x1f]', '', s)
    s = re.sub(r'\s+', ' ', s).strip()
    return s[:maxlen].rstrip() or "untitled"


# ------------------------------ input loading -------------------------------

USER_AGENT = ("Mozilla/5.0 (compatible; sep2epub/1.0; "
              "+https://plato.stanford.edu/)")
# Minimum spacing between requests, to be polite to the SEP server. This is a
# floor, not an added pause: since each fetch already takes ~0.2s, it almost
# never actually waits — it only kicks in for very fast/cached responses.
DOWNLOAD_MIN_INTERVAL = 0.25
_last_request = [0.0]


def _http_get(url, retries=2):
    wait = DOWNLOAD_MIN_INTERVAL - (time.monotonic() - _last_request[0])
    if wait > 0:
        time.sleep(wait)
    try:
        for attempt in range(retries + 1):
            try:
                req = urllib.request.Request(
                    url, headers={"User-Agent": USER_AGENT})
                with urllib.request.urlopen(req, timeout=30) as r:
                    return r.read()
            except Exception:                    # noqa: BLE001
                if attempt >= retries:
                    raise
                time.sleep(0.6 * (attempt + 1))  # brief backoff, then retry
    finally:
        _last_request[0] = time.monotonic()


def download_sep_entry(url, dest):
    """Download a live SEP entry page plus its images and any supplementary
    pages (and their images) into `dest`, mirroring the layout of a saved
    entry folder so the rest of the pipeline can treat it as a local input.
    Returns the path to the saved main document (index.html)."""
    dest = Path(dest)
    parsed = urlparse(url)
    if not parsed.scheme or not parsed.netloc:
        raise ConversionError(f"not a valid URL: {url}")
    # establish the entry's base (directory) URL and path prefix
    if parsed.path.endswith("/"):
        base = url
    elif re.search(r"\.html?$", parsed.path, re.I):
        base = urljoin(url, ".")
    else:
        base = url.rstrip("/") + "/"
        url = base
    host = urlparse(base).netloc
    base_path = urlparse(base).path

    def local_for(abs_url):
        p = unquote(urlparse(abs_url).path)
        rel = p[len(base_path):] if p.startswith(base_path) else posixpath.basename(p)
        return dest / (rel or "index.html")

    log(f"downloading {url}")
    try:
        main_html = _http_get(url)
    except Exception as e:                       # noqa: BLE001
        raise ConversionError(f"could not download {url}: {e}") from e
    main_path = dest / "index.html"
    main_path.write_bytes(main_html)

    queue = [(url, main_html)]
    seen_html = {url.rstrip("/")}
    seen_assets = set()

    def save(abs_url):
        tgt = local_for(abs_url)
        try:
            data = _http_get(abs_url)
        except Exception as e:                   # noqa: BLE001
            warn(f"could not download {abs_url}: {e}")
            return None
        tgt.parent.mkdir(parents=True, exist_ok=True)
        tgt.write_bytes(data)
        return data

    while queue:
        page_url, html = queue.pop(0)
        soup = BeautifulSoup(html, "html5lib")
        for img in soup.find_all(["img", "source", "video", "audio"], src=True):
            src = img["src"].strip()
            if not src or src.startswith("data:"):
                continue
            au = urljoin(page_url, src)
            if urlparse(au).netloc != host or au in seen_assets:
                continue
            seen_assets.add(au)
            save(au)
        # entry-local scripts (notably local.js, which carries the page's
        # MathJax macro definitions); the base-path filter skips the shared
        # ../../js/ and ../../MathJax/ framework scripts.
        for sc in soup.find_all("script", src=True):
            au = urljoin(page_url, sc["src"].strip()).split("?")[0]
            pu = urlparse(au)
            if (pu.netloc != host or au in seen_assets
                    or not pu.path.startswith(base_path)):
                continue
            seen_assets.add(au)
            save(au)
        for a in soup.find_all("a", href=True):
            au = urljoin(page_url, a["href"].strip()).split("#")[0]
            pu = urlparse(au)
            if (pu.netloc != host or not re.search(r"\.html?$", pu.path, re.I)
                    or not pu.path.startswith(base_path)):
                continue
            key = au.rstrip("/")
            if key in seen_html or local_for(au).resolve() == main_path.resolve():
                continue
            seen_html.add(key)
            data = save(au)
            if data is not None:
                queue.append((au, data))
                log(f"  + supplement: {local_for(au).name}")
    return main_path


class Workspace:
    """Resolve the input (url / html / zip / dir) into a directory of files."""

    def __init__(self, input_path):
        self.tmp = None
        self.source_url = None
        try:
            if re.match(r"^https?://", str(input_path), re.I):
                self.tmp = tempfile.mkdtemp(prefix="sep2epub-")
                self.dir = Path(self.tmp)
                self.source_url = str(input_path)
                self.main = download_sep_entry(self.source_url, self.dir)
                log(f"main document: {self.main.name}  (assets dir: {self.dir})")
                return
            p = Path(input_path)
            if not p.exists():
                raise ConversionError(f"input not found: {p}")
            if p.is_dir():
                self.dir = p
                self.main = self._find_main(p)
            elif p.suffix.lower() == ".zip":
                self.tmp = tempfile.mkdtemp(prefix="sep2epub-")
                with zipfile.ZipFile(p) as z:
                    z.extractall(self.tmp)
                root = Path(self.tmp)
                # descend if zip wraps a single folder
                entries = [e for e in root.iterdir() if not e.name.startswith("__MACOSX")]
                while len(entries) == 1 and entries[0].is_dir():
                    root = entries[0]
                    entries = list(root.iterdir())
                self.dir = root
                self.main = self._find_main(root)
            else:
                self.dir = p.parent
                self.main = p
            log(f"main document: {self.main.name}  (assets dir: {self.dir})")
        except BaseException:
            self.cleanup()          # don't leave a half-built temp dir behind
            raise

    def cleanup(self):
        """Remove the temp download/extract dir (URL and zip inputs)."""
        if self.tmp:
            shutil.rmtree(self.tmp, ignore_errors=True)
            self.tmp = None

    @staticmethod
    def _find_main(d):
        htmls = sorted(d.rglob("*.htm*"))
        if not htmls:
            raise ConversionError("no HTML files found in input")
        for h in htmls:
            if h.name.lower() == "index.html":
                return h
        # prefer the file with id="aueditable" that is not notes/supplement
        cands = []
        for h in htmls:
            txt = h.read_bytes()[:200000]
            score = 0
            if b"aueditable" in txt:
                score += 2
            if b'id="preamble"' in txt or b"id='preamble'" in txt:
                score += 2
            if h.name.lower().startswith(("notes", "supplement")):
                score -= 3
            cands.append((score, len(txt), h))
        cands.sort(key=lambda t: (-t[0], -t[1]))
        return cands[0][2]

    def find_asset(self, relpath):
        """Find a file referenced relative to the main document; falls back
        to a basename search anywhere in the workspace (handles browser
        'save complete' captures whose _files/ folder was moved or
        renamed)."""
        relpath = unquote(relpath)
        cand = (self.main.parent / relpath).resolve()
        try:
            cand.relative_to(self.dir.resolve())
            if cand.is_file():
                return cand
        except ValueError:
            pass
        base = posixpath.basename(relpath)
        if base:
            hits = sorted(p for p in self.dir.rglob("*")
                          if p.is_file() and p.name == base)
            if hits:
                return hits[0]
        return None


# ------------------------------ doc processing ------------------------------


class SourceDoc:
    def __init__(self, path, is_main=False):
        self.path = path
        self.name = path.name           # e.g. notes.html
        self.stem = slugify(path.stem)  # e.g. notes
        self.is_main = is_main
        self.soup = BeautifulSoup(path.read_bytes(), "html5lib")
        self.content = None             # cleaned BS4 container
        self.h1_text = None
        self.parts = {}                 # named SEP divs (main only)
        self.toc_struct = None
        self.entry_slug = None          # from "how to cite" link, if found


class Chapter:
    def __init__(self, key, title, html, src_stem, in_toc=True):
        self.key = key                  # file stem, e.g. 'sec-02-foo'
        self.title = title
        self.html = html                # html string of the body content
        self.src = src_stem
        self.in_toc = in_toc
        self.file = f"{key}.xhtml"
        self.root = None                # lxml element after math pass
        self.has_math = False
        self.has_svg = False


PRESENTATIONAL = {
    "align": ("text-align", None),
    "valign": ("vertical-align", None),
    "bgcolor": ("background-color", None),
    "width": ("width", "px"),
    "height": ("height", "px"),
    "border": ("border", "px solid"),
    "cellpadding": None,
    "cellspacing": None,
    "hspace": None,
    "vspace": None,
    "nowrap": None,
    "frame": None,
    "rules": None,
    "summary": None,
}


def scrub_attributes(container):
    """Remove obsolete/presentational attributes that break EPUB3 validity,
    folding the common ones into inline CSS so the page still looks right."""
    for el in container.find_all(True):
        if not isinstance(el, Tag):
            continue
        # browser-extension residue (e.g. Dark Reader)
        for k in [k for k in el.attrs if k.lower().startswith("data-darkreader")]:
            del el[k]
        st = el.get("style")
        if st and "--darkreader" in st:
            st = re.sub(r"--darkreader[^:;]*:[^;]*;?", "", st)
            st = st.strip().strip(";").strip()
            if st:
                el["style"] = st
            else:
                del el["style"]
        attrs = dict(el.attrs)
        styles = []
        for k, v in attrs.items():
            kl = k.lower()
            if kl.startswith("on"):
                del el[k]
                continue
            if kl in PRESENTATIONAL:
                spec = PRESENTATIONAL[kl]
                if spec is not None and not isinstance(v, list):
                    prop, unit = spec
                    val = str(v).strip()
                    if val:
                        if unit == "px" and val.isdigit():
                            val += "px"
                        elif unit == "px solid" and val.isdigit():
                            val = (val + "px solid") if val != "0" else "none"
                        # width/height on img stay as attributes (valid there)
                        if not (el.name == "img" and prop in ("width", "height")):
                            styles.append(f"{prop}: {val}")
                            del el[k]
                        continue
                del el[k]
        if styles:
            old = el.get("style", "").rstrip().rstrip(";")
            merged = (old + "; " if old else "") + "; ".join(styles)
            el["style"] = merged


def unrender_mathjax(soup):
    """Browser 'save page complete' captures contain MathJax v2's *rendered*
    output; the original TeX survives in <script type="math/tex"> elements.
    Recover the TeX as \\( \\) / \\[ \\] text and drop the rendered widgets,
    previews, and assistive-MathML duplicates."""
    n = 0
    for sc in list(soup.find_all("script")):
        st = (sc.get("type") or "").lower()
        if st.startswith("math/tex"):
            # NB: .get_text() excludes <script> content in newer bs4
            tex = "".join(str(c) for c in sc.contents)
            disp = "mode=display" in st
            sc.replace_with(NavigableString(
                ("\\[%s\\]" if disp else "\\(%s\\)") % tex))
            n += 1
    if n:
        for cls in ("MathJax_Preview", "MathJax_Display", "MathJax",
                    "MathJax_CHTML", "MathJax_SVG", "MathJax_MathML",
                    "MathJax_Error", "mjx-chtml", "MJX_Assistive_MathML"):
            for el in list(soup.find_all(class_=cls)):
                if el.parent is not None:
                    el.decompose()
        log(f"recovered TeX from {n} pre-rendered MathJax elements")
    return n


def _strip_noise(el):
    """Drop non-content machinery (scripts, styles, forms …) and HTML
    comments from an element, in place."""
    for t in el.find_all(["script", "style", "noscript", "form",
                          "iframe", "button", "input", "link", "meta"]):
        t.decompose()
    for c in el.find_all(string=lambda s: isinstance(s, Comment)):
        c.extract()


def clean_doc(doc):
    """Extract SEP article content and strip site chrome / scripts."""
    soup = doc.soup
    unrender_mathjax(soup)
    container = soup.find(id="aueditable") or soup.find(id="content") or soup.body
    if container is None:
        raise ConversionError(f"{doc.name}: could not locate article content")

    # capture the real entry slug from the "how to cite" link before the
    # academic-tools box (its only home) gets dropped
    a = container.find("a", href=re.compile(r"archinfo\.cgi\?entry="))
    if a is not None:
        m = re.search(r"entry=([\w.\-]+)", a.get("href", ""))
        if m:
            doc.entry_slug = m.group(1)

    _strip_noise(container)

    # convert <a name="..."> to id targets
    for a in container.find_all("a"):
        nm = a.get("name")
        if nm:
            if not a.get("id"):
                a["id"] = nm
            del a["name"]
    # A note whose anchor is the numbered back-link itself (older entries:
    # <p><a id="note-1" href="...">1.</a> text</p>; most put the id on a
    # div around the note) would pop up as just "1." in a reader: move the
    # id to the paragraph so the popup shows the whole note.
    for a in container.find_all("a", id=re.compile(r"^note-?\d")):
        p = a.parent
        if (p is not None and p.name in ("p", "div") and not p.get("id")
                and a.get_text(strip=True) and p.find(True) is a):
            p["id"] = a["id"]
            del a["id"]

    parts = {}
    for pid in ("pubinfo", "preamble", "toc", "main-text", "bibliography",
                "academic-tools", "other-internet-resources",
                "related-entries", "article-copyright"):
        el = container.find(id=pid)
        if el is None and pid == "article-copyright":
            # lives outside #aueditable on (at least older) SEP pages;
            # pull it in so the colophon and dc:rights can use it
            el = soup.find(id=pid)
            if el is not None:
                el = el.extract()
                _strip_noise(el)
                scrub_attributes(el)
        parts[pid] = el

    if parts["toc"] is not None:
        doc.toc_struct = parse_sep_toc(parts["toc"])
        parts["toc"].decompose()
        parts["toc"] = None

    if parts["academic-tools"] is not None:
        parts["academic-tools"].decompose()
        parts["academic-tools"] = None

    if not doc.is_main and parts["article-copyright"] is not None:
        parts["article-copyright"].decompose()
        parts["article-copyright"] = None

    h1 = container.find("h1")
    if h1 is None:
        # SEP's supplements and notes pages have no h1: their title is the
        # first h2 ("Notes to X", "History of the Ackermann function")
        h1 = container.find("h2")
    if h1 is not None:
        doc.h1_text = h1.get_text(" ", strip=True)

    scrub_attributes(container)
    _modernize_html(container)
    doc.content = container
    doc.parts = parts


# HTML 4 presentational elements that older SEP entries still use (<font> in a
# dozen entries, <center> in a few). They render in browsers but are invalid
# in EPUB 3 XHTML; each is a span/div with the equivalent inline style.
_FONT_SIZES = {"1": "x-small", "2": "small", "3": "medium", "4": "large",
               "5": "x-large", "6": "xx-large", "7": "xxx-large",
               "+1": "larger", "+2": "x-large", "-1": "smaller",
               "-2": "x-small"}


def _modernize_html(container):
    """Rewrite obsolete HTML 4 elements as valid XHTML 5 equivalents."""
    for el in container.find_all(["font", "center", "tt", "big", "strike",
                                  "nobr", "acronym"]):
        styles = []
        if el.name == "font":
            if el.get("color"):
                styles.append("color: " + el["color"].strip())
            if el.get("face"):
                styles.append("font-family: " + el["face"].strip())
            size = _FONT_SIZES.get((el.get("size") or "").strip())
            if size:
                styles.append("font-size: " + size)
            for k in ("color", "face", "size"):
                if k in el.attrs:
                    del el[k]
            el.name = "span"
        elif el.name == "center":
            styles.append("text-align: center")
            el.name = "div"
        elif el.name == "tt":
            el.name = "code"
        elif el.name == "big":
            styles.append("font-size: larger")
            el.name = "span"
        elif el.name == "strike":
            el.name = "s"
        elif el.name == "nobr":
            styles.append("white-space: nowrap")
            el.name = "span"
        elif el.name == "acronym":
            el.name = "abbr"
        if styles:
            old = (el.get("style") or "").rstrip().rstrip(";")
            el["style"] = (old + "; " if old else "") + "; ".join(styles)


def parse_sep_toc(toc_div):
    """Parse SEP's own table of contents into a nested structure."""
    def parse_ul(ul):
        items = []
        for li in ul.find_all("li", recursive=False):
            a = li.find("a", recursive=False) or li.find("a")
            if a is None:
                continue
            href = a.get("href", "").strip()
            frag = href[1:] if href.startswith("#") else None
            label = a.get_text(" ", strip=True)
            sub = []
            for child_ul in li.find_all(["ul", "ol"], recursive=False):
                sub.extend(parse_ul(child_ul))
            if label:
                items.append({"label": label, "frag": frag, "href": href,
                              "children": sub})
        return items

    items = []
    for ul in toc_div.find_all(["ul", "ol"], recursive=False):
        items.extend(parse_ul(ul))
    if not items:
        for ul in toc_div.find_all(["ul", "ol"]):
            items.extend(parse_ul(ul))
            break
    # supplements are often listed after the list, as <p><a href="x.html">
    for p in toc_div.find_all("p", recursive=False):
        for a in p.find_all("a", href=True):
            label = a.get_text(" ", strip=True)
            href = a["href"].strip()
            if label:
                items.append({"label": label,
                              "frag": href[1:] if href.startswith("#") else None,
                              "href": href, "children": []})
    return items


# ------------------------------ metadata ------------------------------------


MONTHS = {
    "January": 1,
    "February": 2,
    "March": 3,
    "April": 4,
    "May": 5,
    "June": 6,
    "July": 7,
    "August": 8,
    "September": 9,
    "October": 10,
    "November": 11,
    "December": 12
}


def parse_sep_date(text):
    m = re.search(r"([A-Z][a-z]+)\s+(\d{1,2}),\s+(\d{4})", text or "")
    if not m:
        return None
    mon = MONTHS.get(m.group(1))
    if not mon:
        for full, i in MONTHS.items():
            if full.startswith(m.group(1)[:3]):
                mon = i
                break
    if not mon:
        return None
    try:
        return datetime.date(int(m.group(3)), mon, int(m.group(2)))
    except ValueError:
        return None


def extract_metadata(doc, workspace, override_title=None):
    soup = doc.soup
    meta = {}

    # title
    title = override_title
    if not title:
        m = soup.find("meta", attrs={"name": re.compile(r"^DC\.title$", re.I)})
        if m and m.get("content"):
            title = m["content"].strip()
    if not title and doc.h1_text:
        title = doc.h1_text
    if not title and soup.title:
        title = re.sub(r"\s*\(Stanford Encyclopedia of Philosophy.*?\)\s*$",
                       "", soup.title.get_text(strip=True))
    meta["title"] = title or "Untitled SEP Entry"

    # authors
    authors = [normalize_author(m["content"].strip()) for m in
               soup.find_all("meta", attrs={"name": re.compile(r"^DC\.creator$", re.I)})
               if m.get("content")]
    if not authors:
        cpy = doc.parts.get("article-copyright")
        if cpy is not None:
            txt = cpy.get_text(" ", strip=True)
            m = re.search(r"\bby\b(.*)", txt, re.S)
            if m:
                names = m.group(1)
                names = re.sub(r"\S+@\S+", "", names)
                names = re.sub(r"[<>]", "", names)
                parts = re.split(r",| and ", names)
                authors = [p.strip() for p in parts if p.strip() and "@" not in p]
    meta["authors"] = authors

    # publication info line
    pubinfo = doc.parts.get("pubinfo")
    meta["pubinfo"] = pubinfo.get_text(" ", strip=True) if pubinfo is not None else ""
    pdate = None
    if meta["pubinfo"]:
        dates = re.findall(r"[A-Z][a-z]+\s+\d{1,2},\s+\d{4}", meta["pubinfo"])
        if dates:
            pdate = parse_sep_date(dates[-1])
    meta["date"] = pdate

    # copyright text
    cpy = doc.parts.get("article-copyright")
    meta["rights"] = cpy.get_text(" ", strip=True) if cpy is not None else ""

    # source url
    url = getattr(workspace, "source_url", None)
    if not url:
        link = soup.find("link", rel=lambda v: v and "canonical" in v)
        if link and link.get("href"):
            url = link["href"]
    if not url:
        og = soup.find("meta", attrs={"property": "og:url"})
        if og and og.get("content"):
            url = og["content"]
    if not url and doc.entry_slug:
        url = f"https://plato.stanford.edu/entries/{doc.entry_slug}/"
    if not url:
        slug = workspace.dir.name if workspace.dir.name not in (".", "") else None
        if workspace.main.stem.lower() not in ("index",):
            slug = workspace.main.stem
        slug = slugify(slug or meta["title"])
        url = f"https://plato.stanford.edu/entries/{slug}/"
    if not url.endswith("/") and "." not in posixpath.basename(urlparse(url).path):
        url += "/"
    meta["url"] = url
    meta["identifier"] = str(uuid.uuid5(uuid.NAMESPACE_URL, url))
    return meta


# --------------------------- links, ids, images -----------------------------


def collect_and_dedupe_ids(docs):
    """Make ids globally unique across all source docs.
    Returns mapping {(docname, oldid): newid}."""
    mapping = {}
    seen = set()
    for doc in docs:
        for el in doc.content.find_all(True):
            i = el.get("id")
            if not i:
                continue
            new = i
            if new in seen:
                new = f"{doc.stem}-{i}"
                n = 2
                while new in seen:
                    new = f"{doc.stem}-{i}-{n}"
                    n += 1
                el["id"] = new
            seen.add(new)
            mapping[(doc.name, i)] = new
    return mapping


def rewrite_links(docs, id_mapping, base_url, local_doc_names):
    """Rewrite hrefs: local fragments stay fragments (resolved to files later),
    links to local supplementary pages become fragments, everything else is
    made absolute against the entry's canonical URL."""
    note_docs = {n for n in local_doc_names if "note" in n.lower()}
    stem_of = {d.name: d.stem for d in docs}
    for doc in docs:
        for a in doc.content.find_all("a"):
            href = a.get("href")
            if not href:
                continue
            href = href.strip()
            if href.startswith("//"):          # protocol-relative
                a["href"] = "https:" + href
                continue
            parsed = urlparse(href)
            if parsed.scheme in URL_SCHEMES:
                continue  # already absolute / mailto etc.
            if parsed.scheme:
                # "Makinson:1994" — a relative path with a colon, not a URL
                a["href"] = urljoin(base_url, "./" + href)
                continue
            path, frag = parsed.path, parsed.fragment
            if not path:  # pure fragment
                newid = id_mapping.get((doc.name, frag), frag)
                a["href"] = "#" + newid
                # remembered so a target SEP itself never defined can still
                # be turned into a link to the online page (see finalize)
                a["data-sep-src"] = doc.name
                continue
            base = posixpath.basename(unquote(path))
            if base in local_doc_names and not path.startswith(".."):
                if frag:
                    newid = id_mapping.get((base, frag), frag)
                    a["href"] = "#" + newid
                else:
                    a["href"] = "#docstart-" + stem_of.get(
                        base, slugify(Path(base).stem))
                a["data-sep-src"] = base
                if base in note_docs and not doc.name == base:
                    a["data-noteref"] = "1"
            else:
                a["href"] = urljoin(base_url, href)


def process_images(docs, workspace, base_url):
    """Embed local images; returns {epub_name: Path}. Missing local images
    become links to the online copy."""
    assets = {}
    used_names = set()
    for doc in docs:
        for img in list(doc.content.find_all("img")):
            src = (img.get("src") or "").strip()
            if not src:
                img.decompose()
                continue
            parsed = urlparse(src)
            if parsed.scheme or src.startswith("//"):
                warn(f"remote image left as link: {src}")
                repl = make_image_placeholder(doc, img, src)
                img.replace_with(repl)
                continue
            g = doc.path.parent / unquote(parsed.path)
            f = g if g.is_file() else workspace.find_asset(parsed.path)
            if f is None:
                absu = urljoin(base_url, src)
                warn(f"image not found locally ({src}); replaced with link "
                     f"to {absu} — upload the entry folder as a zip to embed it")
                repl = make_image_placeholder(doc, img, absu)
                img.replace_with(repl)
                continue
            key = f.resolve()
            existing = next((n for n, p in assets.items() if p == key), None)
            if existing is None:
                name = slugify(f.stem, 60) + f.suffix.lower()
                n = 2
                while name in used_names:
                    name = f"{slugify(f.stem, 60)}-{n}{f.suffix.lower()}"
                    n += 1
                used_names.add(name)
                assets[name] = key
                existing = name
            img["src"] = "../images/" + existing
            if not img.get("alt"):
                img["alt"] = ""
        # <video>/<audio> (a few supplements animate a model): embed a local
        # file, otherwise link to the online copy like a missing image
        for media in list(doc.content.find_all(["video", "audio"])):
            srcs = [media] if media.get("src") else media.find_all("source", src=True)
            f = None
            for s in srcs:
                src = (s.get("src") or "").strip()
                parsed = urlparse(src)
                if not src or parsed.scheme or src.startswith("//"):
                    continue
                g = doc.path.parent / unquote(parsed.path)
                f = g if g.is_file() else workspace.find_asset(parsed.path)
                if f is not None:
                    break
            if f is None:
                src = next((s.get("src") for s in srcs if s.get("src")), "")
                absu = urljoin(base_url, src) if src else base_url
                warn(f"{media.name} not available locally ({src}); replaced "
                     f"with a link to {absu}")
                a = doc.soup.new_tag("a", href=absu)
                a.string = f"[{media.name}: view online]"
                media.replace_with(a)
                continue
            key = f.resolve()
            existing = next((n for n, p in assets.items() if p == key), None)
            if existing is None:
                name = slugify(f.stem, 60) + f.suffix.lower()
                n = 2
                while name in used_names:
                    name = f"{slugify(f.stem, 60)}-{n}{f.suffix.lower()}"
                    n += 1
                used_names.add(name)
                assets[name] = key
                existing = name
            for s in media.find_all("source"):
                s.decompose()
            media["src"] = "../images/" + existing
            media["controls"] = "controls"
            for k in ("autoplay", "loop", "muted"):
                if k in media.attrs:
                    media[k] = k
    return assets


def make_image_placeholder(doc, img, url):
    a = doc.soup.new_tag("a", href=url)
    a.string = f"[image: {img.get('alt') or posixpath.basename(urlparse(url).path) or 'view online'}]"
    return a


# ------------------------------ chaptering ----------------------------------


def nodes_html(nodes):
    return "".join(str(n) for n in nodes)


def _is_anchor_only(n):
    return (isinstance(n, Tag) and n.name == "a" and not n.get_text(strip=True)
            and not n.find(True))


def _is_ws(n):
    return isinstance(n, NavigableString) and not str(n).strip()


def _starts_section(node):
    """An h2, or a div/section whose content opens with one (SEP wraps the
    odd section in its own div, e.g. a 'Further Reading' div before the
    bibliography)."""
    if not isinstance(node, Tag):
        return False
    if node.name == "h2":
        return True
    if node.name in ("div", "section"):
        for c in node.children:
            if _is_ws(c) or _is_anchor_only(c) or isinstance(c, Comment):
                continue
            return isinstance(c, Tag) and c.name == "h2"
    return False


def split_main_text(nodes):
    """Split the main-text nodes into chapters at each h2."""
    out = []  # list of [nodes]
    current = []
    pending = []  # empty anchors directly before an h2 belong with it

    for node in nodes:
        if _starts_section(node):
            out.append(current)
            current = pending + [node]
            pending = []
        elif _is_anchor_only(node) or _is_ws(node):
            pending.append(node)
        else:
            current.extend(pending)
            pending = []
            current.append(node)
    current.extend(pending)
    out.append(current)
    # out[0] = nodes before the first h2 (often empty)
    return out


def _has_content(n):
    if isinstance(n, Comment):
        return False
    if isinstance(n, NavigableString):
        return bool(str(n).strip())
    return bool(n.get_text(strip=True)
                or n.find(["img", "table", "video", "audio", "svg"]))


def _layout_blocks(main):
    """The article container's top-level blocks in document order: each known
    SEP part (by part id) and, between them, runs of whatever SEP left
    outside the named divs — an acknowledgments div after the related
    entries, an extra section or a further-reading div after the main text.
    Those are real content and must not be dropped."""
    known = {id(el): pid for pid, el in main.parts.items() if el is not None}
    blocks = []          # (part id or None, [nodes])
    run = []

    def flush():
        nonlocal run
        if any(_has_content(n) for n in run):
            blocks.append((None, run))
        run = []

    for node in main.content.children:
        if isinstance(node, Tag) and id(node) in known:
            flush()
            blocks.append((known[id(node)], [node]))
        elif isinstance(node, Tag) and node.name == "h1":
            continue
        else:
            run.append(node)
    flush()
    return blocks


def _block_title(nodes, fallback):
    for n in nodes:
        if isinstance(n, Tag):
            h = n if n.name in ("h2", "h3", "h4") else n.find(["h2", "h3", "h4"])
            if h is not None:
                return h.get_text(" ", strip=True)
    return fallback


def chapter_title_from_nodes(nodes, fallback):
    for n in nodes:
        if isinstance(n, Tag):
            h = n if n.name == "h2" else n.find("h2")
            if h is not None:
                return h.get_text(" ", strip=True)
    return fallback


def build_chapters(docs, meta):
    main = docs[0]
    chapters = []

    # --- title page ---------------------------------------------------------
    esc = htmlmod.escape
    authors = ", ".join(meta["authors"]) if meta["authors"] else ""
    tp = ['<div class="sep-titlepage">',
          f'<h1>{esc(meta["title"])}</h1>']
    if authors:
        tp.append(f'<p class="byline">{esc(authors)}</p>')
    tp.append('<p class="sepname">Stanford Encyclopedia of Philosophy</p>')
    if meta["pubinfo"]:
        tp.append(f'<p class="pubinfo">{esc(meta["pubinfo"])}</p>')
    tp.append("</div>")
    chapters.append(Chapter("titlepage", meta["title"], "".join(tp),
                            main.stem, in_toc=False))

    # --- preamble ------------------------------------------------------------
    pre_nodes = []
    pre_nodes.append(f'<span id="docstart-{main.stem}"></span>')
    if main.parts.get("preamble") is not None:
        pre_nodes.append(nodes_html(main.parts["preamble"].contents))
    chapters.append(Chapter("preamble", meta["title"], "".join(pre_nodes),
                            main.stem))

    # --- main text -----------------------------------------------------------
    maintext = main.parts.get("main-text")
    main_nodes = []
    back = []                      # back-matter blocks, in document order
    if maintext is None:
        # fall back: everything left in the container
        maintext = main.content
        for pid, el in main.parts.items():
            if el is not None and el.parent is not None:
                el.extract()
        h1 = maintext.find("h1")
        if h1:
            h1.extract()
        main_nodes = list(maintext.children)
    else:
        # Walk the container in order so content SEP left outside the named
        # divs is kept: a stray run before or right after #main-text joins
        # the main text (an h2 there starts its own chapter); anything after
        # the bibliography (typically #acknowledgments) becomes a chapter in
        # its place among the back matter.
        phase = 0                  # 0 before preamble, 1 before main, 2 after
        for pid, nodes in _layout_blocks(main):
            if pid == "main-text":
                main_nodes.extend(maintext.children)
                phase = 2
            elif pid == "preamble":
                phase = max(phase, 1)
            elif pid in ("pubinfo", "article-copyright"):
                continue
            elif pid is None and phase == 0:
                # e.g. a portrait figure above the title: open the preamble
                pre_nodes.insert(1, nodes_html(nodes))
                chapters[-1].html = "".join(pre_nodes)
            elif pid is None and (phase == 1 or not back):
                main_nodes.extend(nodes)
            else:
                back.append((pid, nodes))
    groups = split_main_text(main_nodes)
    if groups and groups[0] and nodes_html(groups[0]).strip():
        chapters[-1].html += nodes_html(groups[0])  # pre-h2 stragglers -> preamble
    for i, nodes in enumerate(g for g in groups[1:] if g):
        title = chapter_title_from_nodes(nodes, f"Section {i+1}")
        key = f"sec-{i+1:02d}-{slugify(title)}"
        chapters.append(Chapter(key, title, nodes_html(nodes), main.stem))

    # --- back matter -----------------------------------------------------------
    BACK = {"bibliography": ("bibliography", "Bibliography"),
            "other-internet-resources": ("resources", "Other Internet Resources"),
            "related-entries": ("related", "Related Entries")}
    if not back:                   # fallback layout: the known parts only
        back = [(pid, [main.parts[pid]]) for pid in BACK
                if main.parts.get(pid) is not None]
    n_extra = 0
    for pid, nodes in back:
        if pid in BACK:
            key, title = BACK[pid]
            html = nodes_html(nodes[0].contents)
        elif pid is None:
            n_extra += 1
            title = _block_title(nodes, "Additional Material")
            key = f"extra-{n_extra:02d}-{slugify(title)}"
            html = nodes_html(nodes)
        else:
            continue
        chapters.append(Chapter(key, title, html, main.stem))

    # --- supplements (notes etc.) ---------------------------------------------
    for doc in docs[1:]:
        title = doc.h1_text or doc.path.stem
        body = [f'<span id="docstart-{doc.stem}"></span>']
        body.append(nodes_html(doc.content.contents))
        chapters.append(Chapter(f"supp-{doc.stem}", title, "".join(body),
                                doc.stem))

    return chapters


# ------------------------------ math pass -----------------------------------


def _extract_js_object(text, start):
    """Return the source of the {...} object starting at text[start] == '{',
    respecting JS string literals."""
    depth = 0
    i = start
    instr = None
    while i < len(text):
        c = text[i]
        if instr:
            if c == "\\":
                i += 2
                continue
            if c == instr:
                instr = None
        else:
            if c in "'\"":
                instr = c
            elif c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
                if depth == 0:
                    return text[start:i + 1]
        i += 1
    return None


_MACRO_ENTRY_RE = re.compile(
    r"""["']?([A-Za-z]+)["']?\s*:\s*       # macro name
        (\[\s*)?                           # optional [ for the arg form
        (["'])((?:\\.|(?!\3).)*)\3         # JS-escaped body string
        (?:\s*,\s*(\d+))?                  # optional arg count
    """, re.X)


def _js_unescape(s):
    return re.sub(r"\\(.)", r"\1", s)


# SEP's per-entry config file is local.js, but a browser "save complete page"
# capture renames assets to <name>_<hash>.<ext> (e.g. local_9Zpq.js). Match
# both forms so the macro definitions are still found in saved pages.
_LOCAL_JS_RE = re.compile(r"local(?:_[0-9A-Za-z]+)?\.js$", re.I)


def _is_sep_local_js(base):
    return bool(_LOCAL_JS_RE.match(base))


def _find_local_js(workspace):
    """Locate local.js (or a hash-suffixed local_<hash>.js) in the workspace."""
    f = workspace.find_asset("local.js")
    if f is not None:
        return f
    hits = sorted(p for p in workspace.dir.rglob("*")
                  if p.is_file() and _LOCAL_JS_RE.match(p.name))
    return hits[0] if hits else None


def collect_mathjax_config(docs, workspace):
    """Harvest per-entry MathJax settings. SEP defines entry-specific macros
    (e.g. \\amp, \\bK in logic entries) and tag placement in a local.js file
    or an inline config script; without them MathJax emits red merrors.
    Returns (newcommand_defs_tex, tag_side)."""
    texts = []
    saw_local = False
    for doc in docs:
        for sc in doc.soup.find_all("script"):
            src = sc.get("src")
            if src:
                base = posixpath.basename(urlparse(unquote(src)).path)
                if _is_sep_local_js(base) and not saw_local:
                    f = workspace.find_asset(base)
                    if f is not None:
                        texts.append(f.read_text(encoding="utf-8",
                                                 errors="replace"))
                        saw_local = True
            else:
                t = "".join(str(c) for c in sc.contents)
                tl = t.lower()
                if ("macros" in tl or "tagside" in tl
                        or "autonumber" in tl or "equationnumbers" in tl):
                    texts.append(t)
    if not saw_local:  # script tag may have been lost in a partial save
        f = _find_local_js(workspace)
        if f is not None:
            texts.append(f.read_text(encoding="utf-8", errors="replace"))

    macros = {}
    tag_side = None
    tags_mode = None
    for t in texts:
        m = re.search(r"(?i)Macros\s*:\s*\{", t)
        if m:
            obj = _extract_js_object(t, m.end() - 1)
            if obj:
                for em in _MACRO_ENTRY_RE.finditer(obj[1:-1]):
                    name, isarr, _q, body, nargs = em.group(1, 2, 3, 4, 5)
                    if name not in macros:
                        macros[name] = (_js_unescape(body),
                                        int(nargs) if (isarr and nargs) else 0)
        m = re.search(r"[Tt]ag[Ss]ide\s*:\s*([\"'])(left|right)\1", t)
        if m and tag_side is None:
            tag_side = m.group(2)
        # Equation numbering. SEP (MathJax v2) uses
        # `equationNumbers: { autoNumber: "AMS" }`; the default is no numbers,
        # so entries that number (and \ref/\eqref them) must opt in. A few
        # entries instead use MathJax v3's `tags: 'ams'`.
        if tags_mode is None:
            m = re.search(r"(?i)autoNumber\s*:\s*([\"'])(AMS|all|none)\1", t)
            if not m:
                m = re.search(r"(?i)\btags\s*:\s*([\"'])(ams|all|none)\1", t)
            if m:
                tags_mode = m.group(2).lower()

    defs = []
    for name, (body, n) in macros.items():
        if n:
            defs.append("\\newcommand{\\%s}[%d]{%s}" % (name, n, body))
        else:
            defs.append("\\newcommand{\\%s}{%s}" % (name, body))
    if defs:
        log("MathJax macros from page config: "
            + ", ".join("\\" + k for k in sorted(macros)))
    if tags_mode and tags_mode != "none":
        log(f"MathJax equation numbering: {tags_mode}")
    return "".join(defs), (tag_side or "right"), (tags_mode or "none")


def run_math_pass(chapters, mode, debug_dir=None, macros_tex="", tags="none"):
    combined = ["<!DOCTYPE html><html><head><meta charset=\"utf-8\"/>"
                "<title>combined</title></head><body>"]
    if macros_tex:
        # outside any <section>, so it is dropped automatically after the
        # pass; the math pass still sees the definitions first
        combined.append('<div style="display:none">\\('
                        + htmlmod.escape(macros_tex) + '\\)</div>')
    for i, ch in enumerate(chapters):
        combined.append(f'<section class="sep-chap" data-idx="{i}">')
        combined.append(ch.html)
        combined.append("</section>")
    combined.append("</body></html>")
    combined = "".join(combined)

    # SEP positions its proof-tree figures with a leading negative \hspace (a
    # kerning hack tuned for its page width). Rendered as a standalone SVG that
    # shifts the left-hand trees to negative x, outside the SVG's viewBox, so
    # they get clipped away. Drop the leading negative space in a display so
    # every tree stays on-canvas (the row simply centres instead).
    combined = re.sub(r'(\\\[)\s*\\hspace\*?\s*\{\s*-[^}]*\}', r'\1', combined)

    if debug_dir:  # written before the pass, so it survives a MathJax crash
        (Path(debug_dir) / "combined-in.html").write_text(combined,
                                                          encoding="utf-8")

    has_math = bool(MATH_RE.search(combined))
    if not has_math:                             # nothing to convert
        result = combined
    else:
        script = TEX2MATH_BUNDLE if TEX2MATH_BUNDLE.exists() else TEX2MATH
        if not script.exists():
            raise ConversionError(
                f"math converter not found ({TEX2MATH_BUNDLE.name} or "
                f"{TEX2MATH.name}) in {SCRIPT_DIR}")
        if shutil.which("node") is None:
            raise ConversionError(
                "Node.js not found on PATH — install it to convert math")
        with tempfile.NamedTemporaryFile("w", suffix=".html", delete=False,
                                         encoding="utf-8") as f:
            f.write(combined)
            tmpname = f.name
        cmd = ["node", str(script), tmpname]
        if mode == "svg":
            cmd.append("--svg")
        if tags and tags != "none":
            cmd.append("--tags=" + tags)
        log(f"math pass ({'SVG' if mode == 'svg' else 'MathML'}) …")
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True,
                                  encoding="utf-8")
        finally:
            Path(tmpname).unlink(missing_ok=True)
        if proc.returncode != 0:
            raise ConversionError("math conversion failed:\n"
                                  + proc.stderr[-4000:])
        if proc.stderr.strip():
            for line in proc.stderr.strip().splitlines():
                warn("mathjax: " + line)
        result = proc.stdout

    if debug_dir:
        (Path(debug_dir) / "combined-out.html").write_text(result, encoding="utf-8")

    tree = html5lib.parse(result, treebuilder="lxml", namespaceHTMLElements=True)
    sections = [el for el in tree.iter(f"{{{XHTML}}}section")
                if el.get("data-idx") is not None]
    sections.sort(key=lambda el: int(el.get("data-idx")))
    if len(sections) != len(chapters):
        raise ConversionError(
            f"internal error: expected {len(chapters)} sections, "
            f"got {len(sections)} after math pass")
    for ch, sec in zip(chapters, sections):
        ch.root = sec


# --- mathvariant -> real Unicode (MathML Core dropped mathvariant) ----------
# Modern MathML Core renderers ignore mathvariant="script"/"double-struck"/…
# and just show the base letter, so \mathscr{L} and \mathbb{R} come out as a
# plain L and R. Replace such a styled letter with its actual Unicode math
# character (script L = U+2112, double-struck R = U+211D), which every reader
# draws correctly. If there is no mapping the letter is left alone, so a style
# may be lost but a symbol never is.
_MATHVARIANT_STYLE = {
    "bold": "BOLD", "italic": "ITALIC", "bold-italic": "BOLD ITALIC",
    "script": "SCRIPT", "bold-script": "BOLD SCRIPT",
    "fraktur": "FRAKTUR", "bold-fraktur": "BOLD FRAKTUR",
    "double-struck": "DOUBLE-STRUCK",
    "sans-serif": "SANS-SERIF", "bold-sans-serif": "SANS-SERIF BOLD",
    "sans-serif-italic": "SANS-SERIF ITALIC",
    "sans-serif-bold-italic": "SANS-SERIF BOLD ITALIC",
    "monospace": "MONOSPACE",
}
_DIGIT_NAMES = ["ZERO", "ONE", "TWO", "THREE", "FOUR", "FIVE", "SIX",
                "SEVEN", "EIGHT", "NINE"]
# Holes whose Unicode names don't follow the "MATHEMATICAL <style> …" pattern.
_MATHVARIANT_HOLE = {("italic", "h"): "ℎ"}     # italic h = PLANCK CONSTANT


def _mathvariant_char(ch, variant):
    """The Unicode math-alphanumeric character for a base letter/digit under a
    MathML mathvariant, or None if there is no such character."""
    style = _MATHVARIANT_STYLE.get(variant)
    if not style or len(ch) != 1:
        return None
    if (variant, ch) in _MATHVARIANT_HOLE:
        return _MATHVARIANT_HOLE[(variant, ch)]
    if "A" <= ch <= "Z":
        base = "CAPITAL " + ch
    elif "a" <= ch <= "z":
        base = "SMALL " + ch.upper()
    elif "0" <= ch <= "9":
        base = "DIGIT " + _DIGIT_NAMES[ord(ch) - 48]
    else:
        try:
            m = re.match(r"GREEK (SMALL|CAPITAL) LETTER (\w+)$",
                         unicodedata.name(ch))
        except ValueError:
            return None
        if not m:
            return None
        base = ("SMALL " if m.group(1) == "SMALL" else "CAPITAL ") + m.group(2)
    # the canonical name; the Letterlike-block holes (no "MATHEMATICAL"
    # prefix, e.g. U+211D "DOUBLE-STRUCK CAPITAL R"); and the fraktur holes,
    # which Unicode names "BLACK-LETTER".
    alt = "BLACK-LETTER" if style == "FRAKTUR" else style
    for name in (f"MATHEMATICAL {style} {base}", f"{style} {base}",
                 f"{alt} {base}"):
        try:
            return unicodedata.lookup(name)
        except KeyError:
            pass
    return None


def _apply_mathvariant(root):
    """Replace mathvariant-styled letters with their real Unicode characters so
    MathML Core renderers (which ignore mathvariant) show \\mathbb, \\mathscr,
    \\mathfrak etc. correctly instead of a bare letter."""
    tags = {f"{{{MATHML}}}mi", f"{{{MATHML}}}mn", f"{{{MATHML}}}mo",
            f"{{{MATHML}}}mtext"}
    for el in root.iter():
        if el.tag not in tags:
            continue
        var = el.get("mathvariant")
        if not var or var == "normal" or not el.text:
            continue
        new = "".join(_mathvariant_char(c, var) or c for c in el.text)
        if new != el.text:
            el.text = new
            # the character already encodes the style; stop the renderer from
            # additionally italicising a single-letter <mi>
            el.set("mathvariant", "normal")


def _apply_columnalign(root):
    """Make tables keep their columnalign in real readers.

    MathML Core renderers ignore the columnalign attribute (and degrade a
    text-align override on <mtd> to start-alignment), so LaTeX's right/left
    alignment renders centred instead — e.g. an align* block of one-cell
    rows (columnalign="right"), like SEP's rule lists, comes out ragged
    where MathJax right-aligns it to a shared edge, and a two-column align
    block (columnalign="right left", the usual "lhs & = rhs" shape) loses
    the shared '=' edge that holds it together. Mark each such cell with a
    class the stylesheet emulates the alignment for. 'center' is the
    renderer default and needs no marking.

    A single-cell row can always use the flex emulation. In a row of several
    cells only the right-aligned ones can: a flex cell is no longer a table
    cell, so the engine wraps it in an anonymous one, and two flex cells
    side by side share a single anonymous cell and overlap. Left columns
    there settle for start-alignment (any text-align on a cell gives start),
    which is what they want anyway, and a row that would put two flexed
    cells next to each other keeps its right columns centred."""
    for tab in root.iter(MM + "mtable"):
        tcols = (tab.get("columnalign") or "").split()
        rows = [r for r in tab if r.tag in (MM + "mtr", MM + "mlabeledtr")]
        cells = []                           # (cell, effective alignment)
        single_column = True
        flex_right = True
        for row in rows:
            rcols = (row.get("columnalign") or "").split() or tcols
            tds = [c for c in row if c.tag == MM + "mtd"]
            if row.tag == MM + "mlabeledtr" and tds:
                tds = tds[1:]                # the label is not a column
            if len(tds) != 1:
                single_column = False
            aligns = []
            for n, td in enumerate(tds):
                # a short columnalign list repeats its last entry
                col = rcols[n] if n < len(rcols) else (rcols[-1] if rcols
                                                       else "")
                aligns.append(td.get("columnalign") or col)
                cells.append((td, aligns[-1]))
            if any(a == b == "right" for a, b in zip(aligns, aligns[1:])):
                flex_right = False           # adjacent flex cells would merge
        for td, a in cells:
            if a == "left":
                cls = " sep-cell-left" if single_column else " sep-col-left"
            elif a == "right" and (single_column or flex_right):
                cls = " sep-cell-right" if single_column else " sep-col-right"
            else:
                continue
            td.set("class", (td.get("class", "") + cls).strip())


# A handful of characters MathJax emits aren't in Latin Modern Math; map each
# to the visually-equivalent glyph the font does have, so embedding the font
# (--mf) doesn't leave them falling back to the reader's font. Used only in
# --mf mode (without it, the reader's own math font handles them fine).
_FONT_GAP_REMAP = {
    0x25FB: "□",   # ◻ white medium square      -> □ white square (Box)
    0x25FC: "■",   # ◼ black medium square      -> ■ black square
    0x25FD: "▫",   # ◽ white medium-small sq.   -> ▫ white small square
    0x25FE: "▪",   # ◾ black medium-small sq.   -> ▪ black small square
    0x25C7: "◊",   # ◇ white diamond            -> ◊ lozenge (Diamond)
    0x2B26: "◊",   # ⬦ white medium diamond     -> ◊ lozenge
    0x2B25: "♦",   # ⬥ black medium diamond     -> ♦ black diamond suit
}


def _fit_math_to_font(chapters, font_path):
    """Make the MathML renderable in the embedded math font (--mf): remap
    characters the font lacks to equivalents it has, and stop stretching
    operators it can't stretch (e.g. Latin Modern's corner quotes have no size
    variants), so nothing silently falls back to the reader's font. Returns
    the sorted codepoints that *still* have no glyph, for an honest warning."""
    try:
        from fontTools.ttLib import TTFont
        f = TTFont(str(font_path))
        cmap = f.getBestCmap()
        mv = f["MATH"].table.MathVariants if "MATH" in f else None
        stretchable = set()
        if mv and mv.VertGlyphCoverage:
            stretchable.update(mv.VertGlyphCoverage.glyphs)
        if mv and mv.HorizGlyphCoverage:
            stretchable.update(mv.HorizGlyphCoverage.glyphs)
    except Exception:                            # noqa: BLE001
        return []
    leaves = {MM + "mi", MM + "mn", MM + "mo", MM + "mtext"}
    gaps = {}
    for ch in chapters:
        for el in ch.root.iter():
            if el.tag not in leaves or not el.text:
                continue
            out = []
            for c in el.text:
                cp = ord(c)
                if cp < 0x80 or cp in cmap:
                    out.append(c)
                elif cp in _FONT_GAP_REMAP and ord(_FONT_GAP_REMAP[cp]) in cmap:
                    out.append(_FONT_GAP_REMAP[cp])
                else:
                    out.append(c)
                    gaps[cp] = gaps.get(cp, 0) + 1
            el.text = "".join(out)
            # An operator the font can't stretch must not be stretched, or the
            # reader swaps in a font that can — losing the embedded look.
            if (el.tag == MM + "mo" and el.get("stretchy") == "true"
                    and el.text):
                g = cmap.get(ord(el.text[0]))
                if g is not None and g not in stretchable:
                    el.set("stretchy", "false")
    return sorted(gaps)


# --------------------------- chapter finalization ---------------------------


def _fix_display_equations(root, tag_side):
    """Restructure MathJax's display-equation mtables for real readers.

    MathJax wraps align/equation environments in an mtable, but readers'
    mtable layout is unreliable — a one-row tagged equation gets its cells
    spread across the line, and a multi-row align is centred per row so a
    short first line floats above its continuation and the lines read as
    separate equations. So a single tagged equation is flattened, and a
    multi-row align is rebuilt as a left-aligned block (any explicit \\tag
    goes to the margin)."""
    for tab in list(root.iter(MM + "mtable")):
        math = tab.getparent()
        # Only act on a table that is the entire body of a display
        # equation (align / align* / eqnarray). Matrices and cases nest
        # their table inside an mrow/mfenced, so they're left untouched.
        if math is None or math.tag != MM + "math" or len(math) != 1:
            continue
        rows = [r for r in tab
                if r.tag in (MM + "mtr", MM + "mlabeledtr")]
        lrows = [r for r in rows if r.tag == MM + "mlabeledtr"]
        # align/flalign give columnalign="right left ..."; gather is
        # centred, so only realign tables with a left-aligned column.
        is_align = "left" in (tab.get("columnalign") or "")
        simple = (len(rows) == 1 and len(lrows) == 1
                  and len(lrows[0]) == 2)
        if simple:
            label_td, content_td = list(lrows[0])
            holder = math.getparent()
            idx = list(holder).index(math)
            wrap = etree.Element(f"{{{XHTML}}}span")
            wrap.set("class", "sep-eqline sep-eqline-"
                     + ("left" if tag_side == "left" else "right"))
            eqid = label_td.get("id")
            if eqid:
                wrap.set("id", eqid)
            wrap.tail = math.tail
            math.tail = None
            holder.remove(math)
            holder.insert(idx, wrap)
            tag_span = etree.SubElement(wrap, f"{{{XHTML}}}span")
            tag_span.set("class", "sep-eqtag sep-eqtag-"
                         + ("left" if tag_side == "left" else "right"))
            tag_math = etree.SubElement(tag_span, MM + "math")
            for c in list(label_td):
                tag_math.append(c)
            math.set("class",
                     (math.get("class", "") + " sep-eqmath").strip())
            math.remove(tab)
            for c in list(content_td):
                math.append(c)
            wrap.append(math)
        elif len(rows) >= 2 and (lrows or is_align):
            # Genuine multi-row alignment (e.g. an inequality continued
            # across lines). A block <math> mtable is centred per row, so
            # a short first line ("U(...) <=") floats centred above its
            # continuation and the lines read as separate equations; and
            # mlabeledtr numbers aren't drawn at all. Fix: render the whole
            # thing as a LEFT-aligned block so the lines stay joined into
            # one equation, lifting any explicit \tag into an absolutely-
            # positioned column at the right (or left) margin.
            holder = math.getparent()
            idx = list(holder).index(math)
            nums = []                     # (id, [label children]) per row
            for r in rows:
                if r.tag == MM + "mlabeledtr":
                    label = list(r)[0]
                    nums.append((label.get("id"), list(label)))
                    r.remove(label)
                    r.tag = MM + "mtr"
                else:
                    nums.append((None, None))
            has_nums = any(kids for _, kids in nums)
            wrap = etree.Element(f"{{{XHTML}}}span")
            cls = "sep-eqalign"
            if has_nums:
                cls += " sep-eqalign-num"
                if tag_side == "left":
                    cls += " sep-eqalign-left"
            wrap.set("class", cls)
            wrap.tail = math.tail
            math.tail = None
            holder.remove(math)
            holder.insert(idx, wrap)
            # inline math so the whole aligned block is centred as one unit
            # while its rows keep their internal left alignment; a display
            # block mtable instead gets centred row-by-row in readers
            math.set("display", "inline")
            math.set("class",
                     (math.get("class", "") + " sep-eqmath").strip())
            # scroll body (+ shrink-wrapping inner box that centres when
            # the equation fits): a wide equation scrolls from the left
            # using the full width, clear of any number in the padding
            eqbody = etree.SubElement(wrap, f"{{{XHTML}}}span")
            eqbody.set("class", "sep-eqbody")
            inner = etree.SubElement(eqbody, f"{{{XHTML}}}span")
            inner.set("class", "sep-eqinner")
            inner.append(math)
            if has_nums:
                col = etree.SubElement(wrap, f"{{{XHTML}}}span")
                col.set("class", "sep-eqnums")
                for nid, kids in nums:
                    cell = etree.SubElement(col, f"{{{XHTML}}}span")
                    cell.set("class", "sep-eqnum")
                    if nid:
                        cell.set("id", nid)
                    if kids:
                        nmath = etree.SubElement(cell, MM + "math")
                        for c in kids:
                            nmath.append(c)


def _fold_sup_sub_math(root):
    """Fold an HTML <sup>/<sub> that wraps a single inline formula into the
    MathML itself.

    Some SEP entries write a superscripted formula as HTML markup around
    math — e.g. ``true<sup>\\(\\calI\\)</sup>`` — instead of TeX ``^``. In the
    browser MathJax renders that fine, but several EPUB readers lay the
    <math> inside <sup>/<sub> out as a block, breaking the line before and
    after the superscript. Rebuild it as an empty-base <msup>/<msub> inside
    a single <math> — exactly the structure MathJax emits for ``\\(^\\calI\\)``,
    which the same readers render correctly (SEP itself uses both spellings,
    sometimes in adjacent bullets, e.g. possibilism-actualism §3.1.1)."""
    for tag, mtag, mark in ((f"{{{XHTML}}}sup", MM + "msup", "^"),
                            (f"{{{XHTML}}}sub", MM + "msub", "_")):
        for el in list(root.iter(tag)):
            kids = [c for c in el if isinstance(c.tag, str)]
            if (len(kids) != 1 or kids[0].tag != MM + "math"
                    or kids[0].get("display") == "block"
                    or (el.text or "").strip()
                    or (kids[0].tail or "").strip()):
                continue
            math = kids[0]
            content = [c for c in math if isinstance(c.tag, str)]
            if not content or (math.text or "").strip():
                continue                       # empty/odd math: leave alone
            math.text = None
            for c in list(math):
                math.remove(c)
            script = etree.SubElement(math, mtag)
            etree.SubElement(script, MM + "mi")          # empty base
            if len(content) == 1:
                content[0].tail = None
                script.append(content[0])
            else:
                row = etree.SubElement(script, MM + "mrow")
                for c in content:
                    row.append(c)
                content[-1].tail = None
            alt = math.get("alttext")
            if alt:
                math.set("alttext", mark + "{" + alt + "}")
            parent = el.getparent()
            idx = list(parent).index(el)
            math.tail = el.tail
            parent.remove(el)
            parent.insert(idx, math)


# MathML token elements: what is written inside one is content, not layout
# indentation — <mtext> if and only if </mtext> means those spaces.
MATH_TOKENS = {"mi", "mn", "mo", "ms", "mtext", "mspace", "mglyph",
               "annotation", "annotation-xml"}


def _strip_math_whitespace(root):
    """Drop the pretty-printing whitespace between MathML elements.

    MathJax indents the MathML it emits, and between elements that
    whitespace means nothing — until a reader sets 'white-space: pre-wrap'
    on <math>, which Readest does (with !important, so a stylesheet can't
    take it back). Every newline and indent then becomes a rendered space:
    cases/align rows drift apart, braces stretch to the gaps, and inline
    formulas grow holes. Nothing else reads it, so the fix is to not ship
    it. Token elements are left alone, along with everything inside them —
    their text is the formula's own spacing."""
    def strip(el):
        if el.tag.rsplit("}", 1)[-1] in MATH_TOKENS:
            return                         # content, and never descend
        if el.text is not None and not el.text.strip():
            el.text = None
        for child in el:
            if not isinstance(child.tag, str):
                continue                   # comment / PI
            if child.tail is not None and not child.tail.strip():
                child.tail = None          # the math element's own tail is
            strip(child)                   # outside <math>, so never touched

    for math in root.iter(MM + "math"):
        strip(math)


GLUE_CHARS = 4          # characters pulled in on each side of inline math
# \Z, not '$': '$' also matches before a trailing newline, which would pull
# the text across the line break the source wrote between word and formula
_GLUE_LEFT_RE = re.compile(r"\S{1,%d}\Z" % GLUE_CHARS)
_GLUE_RIGHT_RE = re.compile(r"\S{1,%d}" % GLUE_CHARS)
NOBR_CLASSES = {"sep-nobr", "sep-eqnum"}   # already white-space: nowrap


def _glue_inline_math(root):
    """Stop a line break from splitting inline math off the characters that
    are glued to it.

    Inline math (a <math>, or the <span> around an SVG formula) is an atomic
    inline box, and engines offer a line break on either side of one even
    where the text has no space there. So a tag SEP writes as "(", math,
    "1)" comes apart as "(*" / "1)" — which is what makes a narrow label
    column stack its labels over two lines (logic-conditionals §6.1, whose
    label cells are 2em wide) — and a formula gets separated from the comma
    that follows it. CSS has no "don't break here", so the characters that
    touch the math move into a nowrap span with it. Only the few nearest
    ones are pulled in: an element boundary is not itself a break
    opportunity, so the rest of a word stays attached anyway, and the span
    is kept too short to matter if a reader needs to break the line
    elsewhere.

    Only breaks that would split a token are removed: adjacent whitespace
    means no glue, so ordinary prose wrapping is untouched."""
    targets = [m for m in root.iter(MM + "math") if m.get("display") != "block"]
    targets += [s for s in root.iter(f"{{{XHTML}}}span")
                if s.get("class") == "sep-math-inline"]
    for node in targets:
        parent = node.getparent()
        if parent is None or not isinstance(parent.tag, str):
            continue
        if not parent.tag.startswith(f"{{{XHTML}}}"):
            continue                       # foreign island: no HTML span here
        if any(c in NOBR_CLASSES
               for a in [parent, *parent.iterancestors()]
               if isinstance(a.tag, str)
               for c in (a.get("class") or "").split()):
            continue                       # already inside a nowrap box
        tail = node.tail or ""
        m = _GLUE_RIGHT_RE.match(tail)
        right = m.group(0) if m else ""
        prev = node.getprevious()
        before = (parent.text if prev is None else prev.tail) or ""
        m = _GLUE_LEFT_RE.search(before)
        left = m.group(0) if m else ""
        kept = before[:len(before) - len(left)]
        # A token can hold two formulas — "(*1)-(*2)", "\(A\)+\(B\)". If the
        # span built for the previous one ends flush against this one (its
        # own glue having eaten the text between them, or this one's), it has
        # to swallow this formula too — even when nothing is glued to this
        # side of it — because two spans in a row would leave exactly the
        # break they exist to prevent.
        joins_prev = (prev is not None and prev.get("class") == "sep-nobr"
                      and len(prev) and not kept)
        if not left and not right and not joins_prev:
            continue
        if left:
            if prev is None:
                parent.text = kept
            else:
                prev.tail = kept
        if joins_prev:
            span = prev
            if left:
                span[-1].tail = (span[-1].tail or "") + left
        else:
            span = etree.Element(f"{{{XHTML}}}span")
            span.set("class", "sep-nobr")
            span.text = left or None
            parent.insert(list(parent).index(node), span)
        span.append(node)                  # lxml moves the node's tail too
        node.tail = right or None
        span.tail = tail[len(right):] or None


def _xhtml_parent(el):
    p = el.getparent()
    return p if (p is not None and isinstance(p.tag, str)
                 and p.tag.startswith(f"{{{XHTML}}}")) else None


def _wrap_display_math(root):
    """Put every display equation in a block scroll box (span.sep-eqbody).

    A too-wide equation then scrolls sideways instead of being clipped or
    pushing the page wider. The box is a wrapper rather than overflow on the
    <math> itself: Readest wraps display math in its own gesture-routed
    scroller and marks it 'fits' whenever the math reports no overflow, so a
    self-scrolling <math> ends up scrollable only by a hidden scrollbar."""
    for math in list(root.iter(MM + "math")):
        if math.get("display") != "block":
            continue
        parent = _xhtml_parent(math)
        if parent is None:
            continue
        pcls = (parent.get("class") or "").split()
        if "sep-eqbody" in pcls or "sep-eqinner" in pcls:
            continue
        box = etree.Element(f"{{{XHTML}}}span")
        box.set("class", "sep-eqbody")
        box.tail = math.tail
        math.tail = None
        parent.insert(list(parent).index(math), box)
        box.append(math)


def _emulate_table_lines(root):
    """MathML Core renderers draw none of an mtable's columnlines / rowlines /
    frame (an \\hline or | in a TeX array). Move them onto per-cell classes
    the stylesheet draws as borders; the attributes are dropped so a renderer
    that does honour them (Gecko) doesn't draw everything twice."""
    def spec(value, n):
        vals = (value or "").split()
        if not vals:
            return [None] * n
        return [vals[i] if i < len(vals) else vals[-1] for i in range(n)]

    for tab in root.iter(MM + "mtable"):
        cols = tab.get("columnlines")
        rws = tab.get("rowlines")
        frame = tab.get("frame")
        if not (cols or rws or (frame and frame != "none")):
            continue
        rows = [r for r in tab if r.tag in (MM + "mtr", MM + "mlabeledtr")]
        rlines = spec(rws, max(len(rows) - 1, 0))
        for i, row in enumerate(rows):
            tds = [c for c in row if c.tag == MM + "mtd"]
            if row.tag == MM + "mlabeledtr" and tds:
                tds = tds[1:]
            clines = spec(cols, max(len(tds) - 1, 0))
            for j, td in enumerate(tds):
                cls = []
                if i > 0 and rlines[i - 1] in ("solid", "dashed"):
                    cls.append("sep-bt-" + rlines[i - 1])
                if j > 0 and clines[j - 1] in ("solid", "dashed"):
                    cls.append("sep-bl-" + clines[j - 1])
                if cls:
                    td.set("class", (td.get("class", "") + " "
                                     + " ".join(cls)).strip())
        if frame in ("solid", "dashed"):
            tab.set("class", (tab.get("class", "") + " sep-frame-" + frame)
                    .strip())
        for k in ("columnlines", "rowlines", "frame"):
            if k in tab.attrib:
                del tab.attrib[k]


def _emulate_menclose(root):
    """menclose (\\boxed, a TeX array's \\hline rules, Fitch-style proof
    bars) is not in MathML Core and renders as a bare mrow in Blink. Make it
    an mrow with a class per notation that the stylesheet draws."""
    for enc in list(root.iter(MM + "menclose")):
        notations = (enc.attrib.pop("notation", None) or "longdiv").split()
        enc.tag = MM + "mrow"
        cls = ["sep-enc"] + ["sep-enc-" + n for n in notations]
        if enc.get("data-padding") == "0":
            cls.append("sep-enc-nopad")      # e.g. an array's \hline rules
        enc.set("class", (enc.get("class", "") + " " + " ".join(cls)).strip())


def _split_linebreaks(root):
    """A TeX \\\\ outside any environment becomes <mspace linebreak="newline">,
    which MathML Core ignores, running the lines together. Split the
    formula into one <math> per line (display math stacks; inline math gets
    a <br/>), when the break sits at the formula's top level."""
    for math in list(root.iter(MM + "math")):
        parent = _xhtml_parent(math)
        if parent is None:
            continue
        kids = [c for c in math if isinstance(c.tag, str)]
        top = math
        if len(kids) == 1 and kids[0].tag == MM + "mrow" and not (math.text or "").strip():
            top = kids[0]
        breaks = [c for c in top if c.tag == MM + "mspace"
                  and c.get("linebreak") == "newline"]
        if not breaks:
            continue
        runs, run = [], []
        for c in list(top):
            if c in breaks:
                runs.append(run)
                run = []
            else:
                run.append(c)
        runs.append(run)
        runs = [r for r in runs if r]
        if len(runs) < 2:
            continue
        display = math.get("display") == "block"
        idx = list(parent).index(math)
        tail = math.tail
        for c in list(top):            # detach everything from the original
            top.remove(c)
        if top is not math:
            math.remove(top)
        pieces = []
        for n, run in enumerate(runs):
            if n == 0:
                m = math
            else:
                m = etree.Element(MM + "math")
                for k, v in math.attrib.items():
                    if k not in ("id", "alttext"):
                        m.set(k, v)
            for c in run:
                m.append(c)
            pieces.append(m)
        parent.remove(math)
        math.tail = None
        pos = idx
        for n, m in enumerate(pieces):
            parent.insert(pos, m)
            pos += 1
            if not display and n < len(pieces) - 1:
                parent.insert(pos, etree.Element(f"{{{XHTML}}}br"))
                pos += 1
        pieces[-1].tail = tail


def _link_math_refs(root):
    """\\ref / \\eqref come out as an mrow carrying an href (MathML Core has no
    links). When that mrow is the whole formula, wrap the <math> in an XHTML
    <a> so the reference is clickable everywhere; the fragment is resolved
    with the other links. An href deeper inside a formula just gets its
    fragment cleaned up."""
    for el in list(root.iter()):
        if not (isinstance(el.tag, str) and el.tag.startswith(MM)
                and el.get("href")):
            continue
        href = unquote(el.get("href"))
        if href.startswith("#"):
            frag = NCNAME_BAD_RE.sub("-", href[1:])
            if not re.match(r"[A-Za-z_]", frag):
                frag = "x" + frag
            href = "#" + frag
        el.set("href", href)
        math = el.getparent()
        while math is not None and math.tag != MM + "math":
            math = math.getparent()
        if math is None or _xhtml_parent(math) is None:
            continue
        # the formula is the reference itself, or a short inline one around
        # it like "(\ref{eq})": link the whole formula
        whole = (el.getparent() is math and len(math) == 1
                 and not (math.text or "").strip())
        if not whole:
            n_hrefs = sum(1 for x in math.iter() if x.get("href"))
            text = "".join("".join(math.itertext()).split())
            whole = (math.get("display") != "block" and n_hrefs == 1
                     and len(text) <= 12)
        if not whole:
            continue
        a = etree.Element(f"{{{XHTML}}}a")
        a.set("href", href)
        parent = math.getparent()
        a.tail = math.tail
        math.tail = None
        parent.insert(list(parent).index(math), a)
        a.append(math)
        del el.attrib["href"]
        if el.get("class") == "MathJax_ref":
            del el.attrib["class"]


def _zero_edge_spacing(root):
    """TeX puts no space before a formula's first operator or after its
    last (a lone \\wedge is an Ord; "x =" ends flush), but MathML Core
    applies an operator's lspace/rspace at the edges too, so "(∧, ∨)" and a
    trailing comma float away from their neighbours. Zero the outer side of
    a first/last top-level <mo>, which is what MathJax's own output does."""
    for math in root.iter(MM + "math"):
        kids = [c for c in math if isinstance(c.tag, str)]
        if (len(kids) == 1 and kids[0].tag == MM + "mrow"
                and not (math.text or "").strip()):
            kids = [c for c in kids[0] if isinstance(c.tag, str)]
        if not kids:
            continue
        first, last = kids[0], kids[-1]
        if first.tag == MM + "mo" and "lspace" not in first.attrib:
            first.set("lspace", "0em")
        if last.tag == MM + "mo" and "rspace" not in last.attrib:
            last.set("rspace", "0em")


def _tex_errors(root):
    """What MathJax could not typeset: merror nodes and the red mtext the
    noundefined extension leaves for an unknown macro."""
    errs = []
    for e in root.iter(MM + "merror"):
        errs.append(e.get("data-mjx-error") or "".join(e.itertext()).strip())
    for e in root.iter(MM + "mtext"):
        if e.get("mathcolor") == "red":
            errs.append("undefined " + (e.text or "").strip())
    return errs


def finalize_chapters(chapters, css_name="style.css", book_title="",
                      tag_side="right", base_url=""):
    """Turn parsed <section> elements into standalone XHTML docs; collect ids;
    rewrite fragment links to point at the right chapter files."""
    id_to_file = {}
    id_renames = {}
    total_math = 0
    total_svg = 0
    tex_errors = {}

    for ch in chapters:
        root = etree.Element(f"{{{XHTML}}}html",
                             nsmap={None: XHTML, "epub": EPUB})
        head = etree.SubElement(root, f"{{{XHTML}}}head")
        title_el = etree.SubElement(head, f"{{{XHTML}}}title")
        title_el.text = ch.title or book_title or "Untitled"
        etree.SubElement(head, f"{{{XHTML}}}meta", charset="utf-8")
        etree.SubElement(head, f"{{{XHTML}}}link",
                         rel="stylesheet", type="text/css",
                         href="../styles/" + css_name)
        body = etree.SubElement(root, f"{{{XHTML}}}body")
        body.set("class", "sep")

        sec = ch.root
        body.text = sec.text
        for child in list(sec):
            body.append(child)
        ch.root = root

        # display-equation mtables -> reader-safe flattened/realigned markup
        _fix_display_equations(root, tag_side)

        # HTML <sup>/<sub> around inline math -> msup/msub inside the math
        # (readers break the line around a <math> nested in <sup>/<sub>)
        _fold_sup_sub_math(root)

        # mathvariant letters (\mathbb, \mathscr, …) -> real Unicode chars
        _apply_mathvariant(root)

        # table/row columnalign -> per-cell attributes the stylesheet can
        # emulate (MathML Core renderers ignore columnalign itself)
        _apply_columnalign(root)
        # likewise table rules and menclose, which Blink doesn't draw at all
        _emulate_table_lines(root)
        _emulate_menclose(root)
        # a top-level \\ in a formula -> one <math> per line
        _split_linebreaks(root)
        # no operator spacing at a formula's edges (TeX has none there)
        _zero_edge_spacing(root)
        # display equations sit in a block scroll box (never clipped)
        _wrap_display_math(root)
        # \ref / \eqref -> real XHTML links
        _link_math_refs(root)

        # defensively give every multi-child table cell an explicit mrow so
        # engines that skip the implicit-row step still lay it out compactly
        for td in root.iter(MM + "mtd"):
            kids = [c for c in td if isinstance(c.tag, str)]
            if len(kids) > 1:
                row = etree.Element(MM + "mrow")
                row.text = td.text
                td.text = None
                for c in list(td):
                    row.append(c)
                td.append(row)

        # drop empty <math/> left over from macro-definition-only blocks
        for m in list(root.iter(f"{{{MATHML}}}math")):
            if len(m) == 0 and not (m.text or "").strip():
                parent = m.getparent()
                tail = m.tail or ""
                prev = m.getprevious()
                if prev is not None:
                    prev.tail = (prev.tail or "") + tail
                else:
                    parent.text = (parent.text or "") + tail
                parent.remove(m)

        # mjx-container (SVG mode) -> span wrappers (span even for display
        # math: a div inside <p> violates the XHTML content model)
        for cont in list(root.iter(f"{{{XHTML}}}mjx-container")):
            disp = cont.get("display") == "true"
            cont.tag = f"{{{XHTML}}}span"
            for k in list(cont.attrib):
                if k not in ("style", "class"):
                    del cont.attrib[k]
            cont.set("class", "sep-math-display" if disp else "sep-math-inline")
            if disp:
                # the container's min-width (a tagged equation's real width)
                # would force the block itself past a narrow column; the svg
                # inside carries the same min-width and scrolls in the box
                st = re.sub(r"min-width:[^;]*;?", "", cont.get("style", ""))
                st = st.strip().rstrip(";").strip()
                cont.set("style", (st + "; " if st else "") +
                         "display:block; text-align:center; margin:0.7em 0")
                # a wide equation (wider than a phone column at 1ex ≈ 8px)
                # scrolls sideways; narrower ones keep overflow visible so a
                # proof tree whose viewBox came up short is never clipped.
                # (A tagged equation is width="100%" with its real width as a
                # min-width in the style.)
                svg = cont.find(f"{{{SVGNS}}}svg")
                m = None
                if svg is not None:
                    m = (re.match(r"([\d.]+)ex$", svg.get("width") or "")
                         or re.search(r"min-width:\s*([\d.]+)ex",
                                      svg.get("style") or ""))
                if m and float(m.group(1)) > 45:
                    cont.set("class", "sep-math-display sep-scroll")

        # MathJax's indentation inside <math> renders as spaces wherever a
        # reader puts white-space:pre-wrap on math (Readest does)
        _strip_math_whitespace(root)

        # keep inline math glued to the characters it touches (runs last, so
        # it sees the final shape of both MathML and SVG-mode inline math)
        _glue_inline_math(root)

        # data-noteref -> epub:type="noteref"
        for a in root.iter(f"{{{XHTML}}}a"):
            if a.get("data-noteref"):
                del a.attrib["data-noteref"]
                a.set(f"{{{EPUB}}}type", "noteref")

        # collect ids (sanitizing chars invalid in XML NCNames, e.g. the
        # colon in MathJax's "mjx-eqn:1")
        for el in root.iter():
            if isinstance(el.tag, str):
                i = el.get("id")
                if i:
                    new = NCNAME_BAD_RE.sub("-", i)
                    if not re.match(r"[A-Za-z_]", new):
                        new = "x" + new
                    if new != i:
                        el.set("id", new)
                        id_renames[i] = new
                        i = new
                    if i in id_to_file:
                        # duplicate across chapters shouldn't happen; rename
                        new = i + "-x"
                        el.set("id", new)
                        id_to_file[new] = ch.file
                    else:
                        id_to_file[i] = ch.file

        ch.has_math = any(True for _ in root.iter(f"{{{MATHML}}}math"))
        ch.has_svg = any(True for _ in root.iter(f"{{{SVGNS}}}svg"))
        total_math += sum(1 for _ in root.iter(f"{{{MATHML}}}math"))
        total_svg += sum(1 for _ in root.iter(f"{{{SVGNS}}}svg"))
        for e in _tex_errors(root):
            tex_errors[e] = tex_errors.get(e, 0) + 1

    # second pass: fragment hrefs -> file#frag (applying id renames). A
    # target that exists nowhere (SEP's own dangling anchors — a dozen
    # entries have one) becomes a link to the online page instead of a
    # broken fragment, so the book still validates.
    unresolved = set()
    for ch in chapters:
        for a in ch.root.iter():
            if not isinstance(a.tag, str):
                continue
            href = a.get("href") or ""
            src = a.attrib.pop("data-sep-src", None)
            if not href.startswith("#"):
                continue
            # MathJax URL-encodes its equation-label fragments (mjx-eqn%3A1)
            href = "#" + unquote(href[1:])
            frag = id_renames.get(href[1:], href[1:])
            f = id_to_file.get(frag)
            if f is None:
                unresolved.add(frag)
                if base_url:
                    a.set("href", urljoin(base_url, src or "") + "#" + href[1:])
            elif f != ch.file:
                a.set("href", f + "#" + frag)
            else:
                a.set("href", "#" + frag)
    if unresolved:
        warn(f"{len(unresolved)} internal link target(s) not in the entry "
             "(SEP's own dangling anchors; linked to the web page instead): "
             + ", ".join(sorted(unresolved)[:8]))
    if tex_errors:
        n = sum(tex_errors.values())
        warn(f"{n} formula(s) MathJax could not typeset (shown in red, as on "
             "the SEP page): " + ", ".join(
                 f"{k} ×{v}" if v > 1 else k
                 for k, v in sorted(tex_errors.items(), key=lambda kv: -kv[1])[:6]))
    return id_to_file, id_renames, total_math, total_svg


def serialize_chapter(ch):
    # html5lib keeps literal xmlns="..." attributes (in the xmlns/2000
    # namespace); lxml would then emit them alongside its own namespace
    # declarations, producing invalid XML. Drop them — lxml declares
    # namespaces itself from element/attribute QNames.
    XMLNS = "{http://www.w3.org/2000/xmlns/}"
    for el in ch.root.iter():
        if not isinstance(el.tag, str):
            continue
        for k in [k for k in el.attrib if k.startswith(XMLNS) or k == "xmlns"]:
            del el.attrib[k]
    # Re-root top-level foreign (MathML/SVG) elements with a default-xmlns
    # declaration so they serialize as <math xmlns="..."> rather than with
    # auto-generated ns0: prefixes (valid either way, but some readers and
    # tools are sloppy about prefixed MathML).
    for ns, extra in ((MATHML, None), (SVGNS, {"xlink": XLINK})):
        pre = "{" + ns + "}"
        for el in list(ch.root.iter()):
            if not (isinstance(el.tag, str) and el.tag.startswith(pre)):
                continue
            parent = el.getparent()
            if parent is None or (isinstance(parent.tag, str)
                                  and parent.tag.startswith(pre)):
                continue  # only the outermost element of each island
            nsmap = {None: ns}
            if extra:
                nsmap.update(extra)
            new = etree.Element(el.tag, nsmap=nsmap)
            for k, v in el.attrib.items():
                new.set(k, v)
            new.text, new.tail = el.text, el.tail
            for c in list(el):
                new.append(c)
            parent.replace(el, new)
    etree.cleanup_namespaces(ch.root, top_nsmap={None: XHTML, "epub": EPUB})
    # Never serialise an empty non-void XHTML element as <span/>: a reader
    # that runs the chapter through an HTML parser (Readest sanitises every
    # section with DOMPurify, which parses as text/html) sees an *opening*
    # tag and nests the rest of the row/section inside it — empty table
    # cells swallowed their neighbours, anchors swallowed paragraphs, and
    # equation-number columns ended up thousands of pixels off the page.
    for el in ch.root.iter(f"{{{XHTML}}}*"):
        if (len(el) == 0 and el.text is None
                and el.tag[len(XHTML) + 2:] not in XHTML_VOID):
            el.text = ""
    body = etree.tostring(ch.root, method="xml", encoding="unicode")
    return ('<?xml version="1.0" encoding="utf-8"?>\n'
            "<!DOCTYPE html>\n" + body + "\n")


XHTML_VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input",
              "link", "meta", "param", "source", "track", "wbr"}


# ------------------------------ navigation ----------------------------------


def build_nav_tree(chapters, toc_struct, id_to_file, meta, id_renames=None,
                   stem_of=None):
    """Return nested [(label, href, children)] for nav.xhtml / NCX."""
    file_of = {ch.key: ch.file for ch in chapters}
    referenced = set()
    id_renames = id_renames or {}
    stem_of = stem_of or {}

    def resolve(it):
        frag, href = it.get("frag"), it.get("href") or ""
        if frag is None and href and not urlparse(href).scheme:
            # a TOC entry for a supplementary page (SEP lists them with a
            # plain "supplement.html" link): point at the page's start anchor
            path, _, f2 = href.partition("#")
            base = posixpath.basename(unquote(path))
            frag = f2 or ("docstart-" + stem_of.get(base, slugify(Path(base).stem)))
        # the ids were sanitised for XML (SEP numbers some "1", "1.1" …)
        frag = id_renames.get(frag, frag) if frag else frag
        if frag and frag in id_to_file:
            return id_to_file[frag] + "#" + frag
        return None

    items = []
    pre = file_of.get("preamble")
    if pre:
        items.append((meta["title"], pre, []))
        referenced.add(pre)

    def conv(struct):
        out = []
        for it in struct:
            href = resolve(it)
            kids = conv(it["children"])
            if href is None:
                if kids:
                    out.extend(kids)
                continue
            referenced.add(href.split("#")[0])
            out.append((it["label"], href, kids))
        return out

    if toc_struct:
        items.extend(conv(toc_struct))

    for ch in chapters:
        if not ch.in_toc:
            continue
        if ch.file not in referenced:
            items.append((ch.title, ch.file, []))
            referenced.add(ch.file)
    return items


def nav_xhtml(nav_tree, css_name="style.css"):
    E = lambda tag: f"{{{XHTML}}}{tag}"
    root = etree.Element(E("html"), nsmap={None: XHTML, "epub": EPUB})
    head = etree.SubElement(root, E("head"))
    t = etree.SubElement(head, E("title"))
    t.text = "Table of Contents"
    etree.SubElement(head, E("meta"), charset="utf-8")
    body = etree.SubElement(root, E("body"))
    nav = etree.SubElement(body, E("nav"))
    nav.set(f"{{{EPUB}}}type", "toc")
    nav.set("id", "toc")
    h = etree.SubElement(nav, E("h1"))
    h.text = "Table of Contents"

    def build_ol(parent, items):
        ol = etree.SubElement(parent, E("ol"))
        for label, href, kids in items:
            li = etree.SubElement(ol, E("li"))
            a = etree.SubElement(li, E("a"), href="text/" + href
                                 if not href.startswith("text/") else href)
            a.text = label or "—"
            if kids:
                build_ol(li, kids)
        return ol

    build_ol(nav, nav_tree)
    etree.cleanup_namespaces(root, top_nsmap={None: XHTML, "epub": EPUB})
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            + etree.tostring(root, method="xml", encoding="unicode") + "\n")


def ncx_xml(nav_tree, meta):
    E = lambda tag: f"{{{NCXNS}}}{tag}"
    root = etree.Element(E("ncx"), nsmap={None: NCXNS}, version="2005-1")
    head = etree.SubElement(root, E("head"))
    for name, content in (("dtb:uid", "urn:uuid:" + meta["identifier"]),
                          ("dtb:depth", "2"),
                          ("dtb:totalPageCount", "0"),
                          ("dtb:maxPageNumber", "0")):
        etree.SubElement(head, E("meta"), name=name, content=content)
    dt = etree.SubElement(root, E("docTitle"))
    tt = etree.SubElement(dt, E("text"))
    tt.text = meta["title"]
    navmap = etree.SubElement(root, E("navMap"))
    counter = [0]

    def add(parent, items):
        for label, href, kids in items:
            counter[0] += 1
            np = etree.SubElement(parent, E("navPoint"),
                                  id=f"np{counter[0]}",
                                  playOrder=str(counter[0]))
            nl = etree.SubElement(np, E("navLabel"))
            tx = etree.SubElement(nl, E("text"))
            tx.text = label or "—"
            etree.SubElement(np, E("content"), src="text/" + href)
            add(np, kids)

    add(navmap, nav_tree)
    return ('<?xml version="1.0" encoding="utf-8"?>\n'
            + etree.tostring(root, method="xml", encoding="unicode") + "\n")


# ------------------------------ OPF / cover ---------------------------------


def opf_xml(meta, chapters, image_assets, cover_name, css_name,
            math_font_name=None, fallback_font_name=None):
    NS = {"opf": OPFNS, "dc": DC}
    root = etree.Element(f"{{{OPFNS}}}package",
                         nsmap={None: OPFNS, "dc": DC},
                         version="3.0")
    root.set("unique-identifier", "uid")
    root.set(f"{{http://www.w3.org/XML/1998/namespace}}lang", "en")

    md = etree.SubElement(root, f"{{{OPFNS}}}metadata")

    def dc_el(tag, text, **attrs):
        el = etree.SubElement(md, f"{{{DC}}}{tag}", **attrs)
        el.text = text
        return el

    dc_el("identifier", "urn:uuid:" + meta["identifier"], id="uid")
    dc_el("title", meta["title"])
    dc_el("language", "en")
    if meta["authors"]:
        # A single, comma-separated creator field rather than multiple
        # dc:creator elements, which readers tend to re-join as "X and Y" or
        # "X, Y, and Z". Plain comma separation is what categorisation tools
        # split on, so "First Last, First Last" stays machine-parseable.
        dc_el("creator", ", ".join(meta["authors"]), id="creator0")
        m = etree.SubElement(md, f"{{{OPFNS}}}meta",
                             refines="#creator0", property="role",
                             scheme="marc:relators")
        m.text = "aut"
    dc_el("publisher", "Metaphysics Research Lab, Stanford University")
    if meta.get("date"):
        dc_el("date", meta["date"].isoformat())
    dc_el("source", meta["url"])
    if meta.get("rights"):
        dc_el("rights", meta["rights"])
    if meta.get("pubinfo"):
        dc_el("description", meta["pubinfo"])
    mod = etree.SubElement(md, f"{{{OPFNS}}}meta", property="dcterms:modified")
    mod.text = datetime.datetime.now(datetime.timezone.utc)\
        .strftime("%Y-%m-%dT%H:%M:%SZ")
    if cover_name:
        etree.SubElement(md, f"{{{OPFNS}}}meta",
                         name="cover", content="cover-img")

    man = etree.SubElement(root, f"{{{OPFNS}}}manifest")
    etree.SubElement(man, f"{{{OPFNS}}}item", id="nav", href="nav.xhtml",
                     attrib={"media-type": "application/xhtml+xml",
                             "properties": "nav"})
    etree.SubElement(man, f"{{{OPFNS}}}item", id="ncx", href="toc.ncx",
                     attrib={"media-type": "application/x-dtbncx+xml"})
    etree.SubElement(man, f"{{{OPFNS}}}item", id="css",
                     href="styles/" + css_name,
                     attrib={"media-type": "text/css"})
    if math_font_name:
        etree.SubElement(man, f"{{{OPFNS}}}item", id="mathfont",
                         href="fonts/" + math_font_name,
                         attrib={"media-type": "font/woff2"})
    if fallback_font_name:
        etree.SubElement(man, f"{{{OPFNS}}}item", id="mathfallback",
                         href="fonts/" + fallback_font_name,
                         attrib={"media-type": "font/woff2"})
    if cover_name:
        etree.SubElement(man, f"{{{OPFNS}}}item", id="cover-img",
                         href="images/" + cover_name,
                         attrib={"media-type": "image/png",
                                 "properties": "cover-image"})
    for i, ch in enumerate(chapters):
        props = []
        if ch.has_math:
            props.append("mathml")
        if ch.has_svg:
            props.append("svg")
        attrib = {"media-type": "application/xhtml+xml"}
        if props:
            attrib["properties"] = " ".join(props)
        etree.SubElement(man, f"{{{OPFNS}}}item", id=f"ch{i}",
                         href="text/" + ch.file, attrib=attrib)
    for name in image_assets:
        mt = mimetypes.guess_type(name)[0] or "application/octet-stream"
        etree.SubElement(man, f"{{{OPFNS}}}item",
                         id="img-" + slugify(name, 50),
                         href="images/" + name,
                         attrib={"media-type": mt})

    spine = etree.SubElement(root, f"{{{OPFNS}}}spine", toc="ncx")
    for i, ch in enumerate(chapters):
        etree.SubElement(spine, f"{{{OPFNS}}}itemref", idref=f"ch{i}")

    return ('<?xml version="1.0" encoding="utf-8"?>\n'
            + etree.tostring(root, method="xml", encoding="unicode",
                             pretty_print=True))


def _font_index():
    """Scan the usual font directories on Linux, macOS and Windows once and
    return {lowercase basename: path} for every TrueType face found."""
    import glob
    dirs = [
        "/usr/share/fonts", "/usr/local/share/fonts",
        os.path.expanduser("~/.fonts"),
        os.path.expanduser("~/.local/share/fonts"),
        os.path.expanduser("~/Library/Fonts"),
        "/Library/Fonts", "/System/Library/Fonts",
        "/System/Library/Fonts/Supplemental",
        os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts"),
    ]
    index = {}
    for d in dirs:
        if not os.path.isdir(d):
            continue
        for p in glob.glob(os.path.join(d, "**", "*.tt[fc]"), recursive=True):
            index.setdefault(os.path.basename(p).lower(), p)
    return index


def _find_cover_fonts():
    """Locate serif TrueType faces (regular, bold, italic) for the cover,
    searching the usual font directories on Linux, macOS and Windows. The
    original code hard-coded the Debian/Ubuntu DejaVu path, which is absent
    on macOS and many other systems. Returns (regular, bold, italic) paths
    (bold/italic fall back to regular), or (None, None, None) if nothing
    suitable is found."""
    families = [
        ("DejaVuSerif.ttf", "DejaVuSerif-Bold.ttf", "DejaVuSerif-Italic.ttf"),
        ("NotoSerif-Regular.ttf", "NotoSerif-Bold.ttf", "NotoSerif-Italic.ttf"),
        ("LiberationSerif-Regular.ttf", "LiberationSerif-Bold.ttf",
         "LiberationSerif-Italic.ttf"),
        ("FreeSerif.ttf", "FreeSerifBold.ttf", "FreeSerifItalic.ttf"),
        ("Georgia.ttf", "Georgia Bold.ttf", "Georgia Italic.ttf"),
        ("Times New Roman.ttf", "Times New Roman Bold.ttf",
         "Times New Roman Italic.ttf"),
        ("times.ttf", "timesbd.ttf", "timesi.ttf"),
    ]
    index = _font_index()
    look = lambda name: index.get(name.lower())
    for reg, bold, ital in families:
        rp = look(reg)
        if rp:
            return rp, (look(bold) or rp), (look(ital) or rp)
    # last resort: any serif-ish font, otherwise any TrueType at all
    for key, p in index.items():
        if any(s in key for s in ("serif", "times", "georgia", "roman")):
            return p, p, p
    for key, p in index.items():
        if key.endswith(".ttf"):
            return p, p, p
    return None, None, None


def _find_sans_fonts():
    """Locate a humanist/grotesque sans (bold, regular) for the cover title,
    Springer-style. Returns (bold, regular); regular falls back to bold, and
    both fall back to the serif bold if no sans is found."""
    families = [
        ("DejaVuSans-Bold.ttf", "DejaVuSans.ttf"),
        ("LiberationSans-Bold.ttf", "LiberationSans-Regular.ttf"),
        ("NotoSans-Bold.ttf", "NotoSans-Regular.ttf"),
        ("Arial Bold.ttf", "Arial.ttf"),
        ("arialbd.ttf", "arial.ttf"),
        ("seguisb.ttf", "segoeui.ttf"),
        ("Verdana Bold.ttf", "Verdana.ttf"),
        ("verdanab.ttf", "verdana.ttf"),
        ("calibrib.ttf", "calibri.ttf"),
        ("FreeSansBold.ttf", "FreeSans.ttf"),
    ]
    index = _font_index()
    look = lambda name: index.get(name.lower())
    for bold, reg in families:
        bp = look(bold)
        if bp:
            return bp, (look(reg) or bp)
    for key, p in index.items():
        if "sans" in key or "arial" in key or "helvetica" in key:
            return p, p
    serif_reg, serif_bold, _ = _find_cover_fonts()
    return (serif_bold or serif_reg), (serif_reg or serif_bold)


def _resolve_asset(stems, exts=(".png", ".jpg", ".jpeg", ".webp")):
    """Locate a bundled cover asset (assets/<stem><ext> next to the script).
    Returns a Path or None."""
    for stem in stems:
        for ext in exts:
            p = SCRIPT_DIR / "assets" / (stem + ext)
            if p.is_file():
                return p
    return None


def _srgb_to_lab(r, g, b):
    """sRGB (0..1) -> CIELAB, for measuring perceptual colour distance."""
    def lin(c):
        return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4
    r, g, b = lin(r), lin(g), lin(b)
    x = (r * 0.4124 + g * 0.3576 + b * 0.1805) / 0.95047
    y = (r * 0.2126 + g * 0.7152 + b * 0.0722)
    z = (r * 0.0193 + g * 0.1192 + b * 0.9505) / 1.08883

    def f(t):
        return t ** (1 / 3) if t > 0.008856 else 7.787 * t + 16 / 116
    fx, fy, fz = f(x), f(y), f(z)
    return 116 * fy - 16, 500 * (fx - fy), 200 * (fy - fz)


def _build_hue_remap(n=512, s=0.60, v=0.42):
    """HSV hue is perceptually lopsided (a uniform sweep lingers in green and
    races through yellow/orange). Precompute the cumulative perceived hue-angle
    (CIELAB) travelled around the wheel at the cover's dominant tone, so a
    uniform random value can be mapped to a hue that is even *to the eye*."""
    import math
    ang = []
    for i in range(n):
        _, a, b = _srgb_to_lab(*colorsys.hsv_to_rgb(i / n, s, v))
        ang.append(math.atan2(b, a))
    cum = [0.0]
    for i in range(1, n + 1):
        d = ang[i % n] - ang[i - 1]
        d = (d + math.pi) % (2 * math.pi) - math.pi   # shortest signed arc
        cum.append(cum[-1] + abs(d))
    return cum, cum[-1], n


_HUE_CUM, _HUE_TOTAL, _HUE_N = _build_hue_remap()


def _perceptual_hue(u):
    """Map a uniform value u in [0,1) to a perceptually evenly distributed
    HSV hue (so a small set of articles spreads across visibly distinct
    colours instead of clustering in the warm/cool families)."""
    import bisect
    target = u * _HUE_TOTAL
    i = max(0, min(bisect.bisect_right(_HUE_CUM, target) - 1, _HUE_N - 1))
    seg = _HUE_CUM[i + 1] - _HUE_CUM[i]
    frac = (target - _HUE_CUM[i]) / seg if seg else 0.0
    return ((i + frac) / _HUE_N) % 1.0


def make_cover(meta, out_path, bg_path=None, logo_path=None):
    try:
        from PIL import Image, ImageDraw, ImageFont, ImageOps
    except ImportError:
        warn("cover: Pillow not installed; skipping cover (pip install Pillow)")
        return None
    W, H = 1600, 2400
    LM, RM = 110, W - 110          # left / right text margins
    fg = (248, 248, 246)           # near-white text

    # --- per-article colour, deterministically seeded from the title --------
    # Two independent axes are drawn from the title: a hue (spread evenly to
    # the eye by _perceptual_hue) and a dominant brightness, so even two
    # entries that happen to hash to nearly the same hue still differ in depth.
    # The palette is deliberately vivid: muted/dark tones collapse every warm
    # hue to brown and every cool hue to teal, which is what made a shelf of
    # covers look samey.
    rng = random.Random(meta["title"])
    h = _perceptual_hue(rng.random())
    base_v = 0.56 + 0.16 * rng.random()          # dominant brightness, per title

    def hsv(s, v):
        v = max(0.0, min(1.0, v))
        return tuple(int(c * 255) for c in colorsys.hsv_to_rgb(h, s, v))

    dark = hsv(0.88, base_v * 0.34)              # rich near-black behind the title
    mid = hsv(0.82, base_v)                      # vivid dominant colour
    light = hsv(0.42, min(0.95, base_v + 0.30))  # soft tint (image duotone only)

    # --- background ---------------------------------------------------------
    if bg_path:
        try:
            src = Image.open(bg_path).convert("L")
            iw, ih = src.size
            scale = max(W / iw, H / ih)          # cover-fit
            src = src.resize((max(1, round(iw * scale)),
                              max(1, round(ih * scale))), Image.LANCZOS)
            sw, sh = src.size
            left, top = (sw - W) // 2, (sh - H) // 2
            src = src.crop((left, top, left + W, top + H))
            img = ImageOps.colorize(src, black=dark, white=light, mid=mid)
        except Exception as e:                   # noqa: BLE001
            warn(f"cover: could not use background image {bg_path}: {e}")
            img = None
    else:
        img = None
    if img is None:
        img = Image.new("RGB", (W, H))           # vertical gradient fallback
        for yy in range(H):
            t = yy / (H - 1)
            row = tuple(round(dark[i] + (mid[i] - dark[i]) * t) for i in range(3))
            img.paste(row, (0, yy, W, yy + 1))

    # dark scrims (top behind author/title, bottom behind the SEP mark) so
    # text stays legible over any image
    scrim = Image.new("L", (W, H), 0)
    for yy in range(H):
        a = 0
        if yy < H * 0.55:
            a = max(a, int(165 * (1 - yy / (H * 0.55))))
        if yy > H * 0.74:
            a = max(a, int(185 * (yy - H * 0.74) / (H * 0.26)))
        if a:
            scrim.paste(a, (0, yy, W, yy + 1))
    img = Image.composite(Image.new("RGB", (W, H), (0, 0, 0)), img, scrim)

    d = ImageDraw.Draw(img)

    # --- fonts --------------------------------------------------------------
    # Prefer the bundled Inter variable font (real weights via the wght axis);
    # fall back to any system sans, faking semibold with a 1px stroke.
    inter_path = SCRIPT_DIR / "assets" / "fonts" / "Inter.ttf"
    use_inter = inter_path.is_file()
    sans_bold, sans_reg = _find_sans_fonts()

    def font(size, weight):
        if use_inter:
            try:
                f = ImageFont.truetype(str(inter_path), size)
                f.set_variation_by_axes([32, weight])   # [opsz, wght]
                return f
            except Exception:                            # noqa: BLE001
                pass
        path = sans_bold if weight >= 600 else sans_reg
        try:
            return ImageFont.truetype(path, size) if path \
                else ImageFont.load_default(size=size)
        except (OSError, TypeError):
            return ImageFont.load_default(size=size)

    if use_inter:
        f_auth, auth_stroke = font(76, 600), 0           # real SemiBold
    else:
        f_auth, auth_stroke = font(76, 400), 1           # regular + faux-bold
    f_sep = font(47, 500)                                # Medium

    def wrap(text, fnt, maxw):
        words, lines, cur = text.split(), [], ""
        for w in words:
            t = (cur + " " + w).strip()
            if d.textlength(t, font=fnt) <= maxw:
                cur = t
            else:
                if cur:
                    lines.append(cur)
                cur = w
        if cur:
            lines.append(cur)
        return lines

    maxw = RM - LM

    def caps(fnt):
        """Cap-band (top offset, baseline) of a font, used for optical metrics
        so blocks are positioned by their visible glyphs, not the line box."""
        b = d.textbbox((0, 0), "H", font=fnt)
        return b[1], b[3]

    # --- compose author + title as one group, optically centred in the upper
    # region so every cover sits the same regardless of how long the title is.
    auth_lines = wrap(", ".join(meta["authors"]), f_auth, maxw) \
        if meta["authors"] else []
    auth_lh = int(f_auth.size * 1.2)
    gap = 56                                     # author block -> title

    t_size = 162                                 # auto-shrink title to fit
    while t_size >= 80:
        f_title = font(t_size, 700)
        t_lines = wrap(meta["title"], f_title, maxw)
        widest = max((d.textlength(ln, font=f_title) for ln in t_lines),
                     default=0)
        if len(t_lines) <= 5 and widest <= maxw:
            break
        t_size -= 6
    t_lh = int(t_size * 1.12)

    a_ct, _ = caps(f_auth)
    t_ct, t_cb = caps(f_title)

    # optical top/bottom of the whole group relative to the top draw-y `top`
    na, nt = len(auth_lines), len(t_lines)
    head = na * auth_lh + gap if na else 0       # space above the title block
    vis_top = (a_ct if na else t_ct)             # offset of first visible cap
    vis_bot = head + (nt - 1) * t_lh + t_cb      # offset of last cap baseline
    center = (330 + H * 0.55) / 2                # mid of the upper region
    top = center - (vis_top + vis_bot) / 2
    top = max(top, 210)                          # keep clear of the top edge

    y = top
    for ln in auth_lines:
        d.text((LM, y), ln, font=f_auth, fill=fg,
               stroke_width=auth_stroke, stroke_fill=fg)
        y += auth_lh
    if na:
        y += gap
    for ln in t_lines:
        d.text((LM, y), ln, font=f_title, fill=fg)
        y += t_lh

    # --- SEP mark (logo + text, bottom-right) -------------------------------
    # The three lines are justified: each is letter-spaced so it spans the
    # same width (that of the widest line), giving a clean flush block.
    sep_lines = ["STANFORD", "ENCYCLOPEDIA", "OF PHILOSOPHY"]
    track = 3                                    # min tracking (widest line)
    line_h = int(f_sep.size * 1.28)

    def raw_w(s):
        return sum(d.textlength(c, font=f_sep) for c in s)

    def natural_w(s):
        return raw_w(s) + track * max(len(s) - 1, 0)

    def draw_justified(x, yy, s, total_w):
        gaps = max(len(s) - 1, 1)
        per = (total_w - raw_w(s)) / gaps
        for c in s:
            d.text((x, yy), c, font=f_sep, fill=fg)
            x += d.textlength(c, font=f_sep) + per

    n = len(sep_lines)
    block_w = max(natural_w(s) for s in sep_lines)
    text_left = RM - block_w
    # Anchor the block's *optical* bottom (cap-bottom of the last line, not the
    # nominal line box) exactly LM from the bottom edge, so the gap from the
    # bottom equals the gap from the right.
    cap = d.textbbox((0, 0), "STANFORD", font=f_sep)
    cap_top, cap_bot = cap[1], cap[3]
    text_top = H - LM - cap_bot - line_h * (n - 1)
    for i, s in enumerate(sep_lines):
        draw_justified(text_left, text_top + i * line_h, s, block_w)

    if logo_path:
        try:
            logo = Image.open(logo_path).convert("RGBA")
            vis_top = text_top + cap_top                 # optical top of caps
            lh = line_h * (n - 1) + (cap_bot - cap_top)  # optical text height
            lw = max(1, round(logo.width * lh / logo.height))
            logo = logo.resize((lw, lh), Image.LANCZOS)
            img.paste(logo, (round(text_left - 44 - lw), round(vis_top)), logo)
        except Exception as e:                   # noqa: BLE001
            warn(f"cover: could not use logo image {logo_path}: {e}")

    img.save(out_path, "PNG")
    return out_path


# --------------------------- math-font subsetting ---------------------------

# Glyphs to always keep when subsetting the math font, so ordinary variables
# and the common operators render even if a given entry happens not to use
# every one: printable ASCII, the Latin-1 letters, the Greek block, and a
# curated set of frequently-seen math operators / relations / brackets. This
# baseline is ~250 glyphs; the savings come from dropping the thousands of
# glyphs Latin Modern Math carries that a typical entry never touches.
_MATHFONT_BASELINE = (
    set(range(0x0020, 0x007F)) |                 # printable ASCII
    set(range(0x00A0, 0x0100)) |                 # Latin-1 supplement
    set(range(0x0370, 0x0400)) |                 # Greek and Coptic
    set(range(0x2032, 0x2036)) |                 # prime marks
    {0x2190, 0x2191, 0x2192, 0x2193, 0x2194, 0x21A6, 0x21D0, 0x21D2,
     0x21D4, 0x2200, 0x2201, 0x2202, 0x2203, 0x2204, 0x2205, 0x2206,
     0x2207, 0x2208, 0x2209, 0x220B, 0x2211, 0x2212, 0x2213, 0x2218,
     0x221A, 0x221E, 0x2227, 0x2228, 0x2229, 0x222A, 0x222B, 0x2234,
     0x2235, 0x223C, 0x2245, 0x2248, 0x2260, 0x2261, 0x2264, 0x2265,
     0x226A, 0x226B, 0x227A, 0x227B, 0x2282, 0x2283, 0x2286, 0x2287,
     0x228E, 0x2293, 0x2294, 0x22A2, 0x22A3, 0x22A4, 0x22A5, 0x22A8,
     0x22A9, 0x22AC, 0x22AD, 0x22C0, 0x22C1, 0x22C5, 0x2308, 0x2309,
     0x230A, 0x230B, 0x27E8, 0x27E9, 0x27F5, 0x27F6, 0x27F7, 0x27F8,
     0x27F9, 0x27FA}
)


def _math_codepoints(chapters):
    """Unicode codepoints the MathML in `chapters` will actually display.

    The baseline, every character that appears as text inside a <math>
    element, and — crucially — the Mathematical *Italic* counterpart of every
    Latin/Greek letter. MathML Core italicises single-letter identifiers via
    `text-transform: math-auto`, so a plain <mi>P</mi> is drawn with U+1D443,
    not U+0050; without the italic glyph the embedded subset can't supply what
    the reader paints and the letter falls back to the body font. Any
    `mathvariant` we couldn't turn into a real character earlier still trips
    the Letterlike + Math Alphanumeric safety net. The subsetter intersects
    the request with the font's cmap, so codepoints the font lacks cost
    nothing.
    """
    cps = set(_MATHFONT_BASELINE)
    has_variant = False
    for ch in chapters:
        for math in ch.root.iter(f"{{{MATHML}}}math"):
            for s in math.itertext():
                cps.update(ord(c) for c in s)
            if not has_variant:
                for el in math.iter():
                    if (el.get("mathvariant") or "normal") != "normal":
                        has_variant = True
                        break
    # math-auto: MathML Core paints a plain single letter with its italic
    # glyph (a <mi>P</mi> shows U+1D443, not U+0050; greek and the phi/epsilon
    # symbol variants likewise), so include the italic Latin and Greek blocks.
    # The subsetter drops any codepoint the font lacks, so this is cheap.
    if any(0x41 <= cp <= 0x7A or 0x370 <= cp <= 0x3FF for cp in cps):
        cps.update(range(0x1D434, 0x1D468))      # Mathematical Italic Latin
        cps.add(0x210E)                          # italic h (Planck-const. hole)
        cps.update(range(0x1D6E2, 0x1D71C))      # Math Italic Greek + symbols
    if has_variant:
        cps.update(range(0x2100, 0x2150))        # Letterlike Symbols
        cps.update(range(0x1D400, 0x1D800))      # Math Alphanumeric Symbols
    return cps


def subset_math_font(src_path, codepoints, dest_path):
    """Subset the math font to `codepoints`, writing a woff2 to `dest_path`.

    Returns `dest_path` only if the subset is provably complete; otherwise
    returns None so the caller embeds the full font. A generated book may be
    relied on for years, so correctness wins over size unconditionally: after
    subsetting, the result is re-opened and every requested codepoint the full
    font actually supports must still be present. If subsetting (or a future
    fontTools change) drops anything we asked for, we detect it and fall back
    to the complete font rather than ship a book that could be missing a
    glyph. The MATH table (stretchy-bracket / radical variants, italic
    corrections) and all layout features are preserved for the kept glyphs.
    """
    try:
        from fontTools import subset as ft_subset
        from fontTools.ttLib import TTFont
    except ImportError:
        warn("--mf: fontTools not installed; embedding the full math font "
             "(`pip install fonttools brotli` enables a much smaller subset)")
        return None
    try:
        import logging
        # fontTools chatters at WARNING about dropping tables it can't subset
        # (e.g. FontForge's FFTM timestamp) — harmless; keep only real errors.
        logging.getLogger("fontTools.subset").setLevel(logging.ERROR)
        opts = ft_subset.Options()
        opts.flavor = "woff2"                # needs brotli
        opts.layout_features = ["*"]         # keep ssty/dtls/… for kept glyphs
        font = TTFont(str(src_path))
        # The codepoints we ask for that this font can actually render — the
        # set the finished subset must contain, no exceptions.
        wanted = {cp for cp in codepoints if cp in font.getBestCmap()}
        subsetter = ft_subset.Subsetter(options=opts)
        subsetter.populate(unicodes=codepoints)
        subsetter.subset(font)
        font.save(str(dest_path))

        # Safety net: verify nothing we needed was lost before trusting it.
        got = set(TTFont(str(dest_path)).getBestCmap())
        missing = wanted - got
        if missing:
            warn(f"--mf: subset dropped {len(missing)} expected glyph(s) "
                 f"(e.g. U+{min(missing):04X}); embedding the full font")
            return None
        return dest_path
    except Exception as e:                   # noqa: BLE001
        warn(f"--mf: math-font subsetting failed ({e}); "
             "embedding the full font")
        return None


def _cover_gaps(gap_cps):
    """For codepoints the primary math font lacks, subset just those glyphs out
    of the bundled comprehensive fallback (STIX Two Math) and embed them, so
    --mf stays self-contained. Returns (subset_path_or_None, covered_cps,
    still_missing_cps)."""
    gap_cps = list(gap_cps)
    if not gap_cps or not MATHFALLBACK_PATH.is_file():
        return None, [], gap_cps
    try:
        from fontTools.ttLib import TTFont
        have = set(TTFont(str(MATHFALLBACK_PATH)).getBestCmap())
    except Exception:                            # noqa: BLE001
        return None, [], gap_cps
    covered = [c for c in gap_cps if c in have]
    missing = [c for c in gap_cps if c not in have]
    if not covered:
        return None, [], missing
    sub = subset_math_font(MATHFALLBACK_PATH, set(covered),
                           _mktemp(".woff2"))
    if sub:
        return sub, covered, missing
    return None, [], gap_cps        # subsetting failed → treat as uncovered


# ------------------------------ EPUB writing --------------------------------

CONTAINER_XML = """<?xml version="1.0" encoding="utf-8"?>
<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">
  <rootfiles>
    <rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>
  </rootfiles>
</container>
"""


def write_epub(out_path, meta, chapters, image_assets, css_text, css_name,
               nav_tree, cover_path, math_font=None, fallback_font=None):
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_path, "w") as z:
        z.writestr(zipfile.ZipInfo("mimetype"), "application/epub+zip",
                   compress_type=zipfile.ZIP_STORED)
        z.writestr("META-INF/container.xml", CONTAINER_XML,
                   compress_type=zipfile.ZIP_DEFLATED)
        cover_name = "cover.png" if cover_path else None
        font_name = MATHFONT_EPUB_NAME if math_font else None
        fallback_name = MATHFALLBACK_EPUB_NAME if fallback_font else None
        z.writestr("OEBPS/content.opf",
                   opf_xml(meta, chapters, image_assets, cover_name, css_name,
                           font_name, fallback_name),
                   zipfile.ZIP_DEFLATED)
        z.writestr("OEBPS/nav.xhtml", nav_xhtml(nav_tree, css_name),
                   zipfile.ZIP_DEFLATED)
        z.writestr("OEBPS/toc.ncx", ncx_xml(nav_tree, meta),
                   zipfile.ZIP_DEFLATED)
        z.writestr("OEBPS/styles/" + css_name, css_text, zipfile.ZIP_DEFLATED)
        for ch in chapters:
            z.writestr("OEBPS/text/" + ch.file, serialize_chapter(ch),
                       zipfile.ZIP_DEFLATED)
        for name, src in image_assets.items():
            z.write(src, "OEBPS/images/" + name, zipfile.ZIP_DEFLATED)
        if cover_path:
            z.write(cover_path, "OEBPS/images/cover.png", zipfile.ZIP_DEFLATED)
        if math_font:
            z.write(math_font, "OEBPS/fonts/" + MATHFONT_EPUB_NAME,
                    zipfile.ZIP_DEFLATED)
        if fallback_font:
            z.write(fallback_font, "OEBPS/fonts/" + MATHFALLBACK_EPUB_NAME,
                    zipfile.ZIP_DEFLATED)


# ------------------------------ self-check ----------------------------------


def self_check(epub_path):
    """Light-weight structural validation: every XHTML/XML file must be
    well-formed; every manifest href must exist; internal links must resolve."""
    errors = []
    with zipfile.ZipFile(epub_path) as z:
        names = set(z.namelist())
        # XML well-formedness
        ids = {}
        for n in names:
            if n.endswith((".xhtml", ".opf", ".ncx", ".xml")):
                try:
                    tree = etree.fromstring(z.read(n))
                    if n.endswith(".xhtml"):
                        ids[n] = {el.get("id") for el in tree.iter()
                                  if isinstance(el.tag, str) and el.get("id")}
                except etree.XMLSyntaxError as e:
                    errors.append(f"{n}: not well-formed XML: {e}")
        # manifest references
        opf = etree.fromstring(z.read("OEBPS/content.opf"))
        for item in opf.iter(f"{{{OPFNS}}}item"):
            href = "OEBPS/" + item.get("href")
            if href not in names:
                errors.append(f"manifest item missing from zip: {href}")
        # internal links
        for n in list(ids):
            tree = etree.fromstring(z.read(n))
            base = posixpath.dirname(n)
            for a in tree.iter():
                href = a.get("href") if isinstance(a.tag, str) else None
                if (not href or a.tag == f"{{{XHTML}}}link"
                        or urlparse(href).scheme):
                    continue
                path, _, frag = href.partition("#")
                target = posixpath.normpath(posixpath.join(base, path)) if path else n
                if path and target not in names:
                    errors.append(f"{n}: broken link to {href}")
                elif frag and target in ids and frag not in ids[target]:
                    errors.append(f"{n}: broken fragment #{frag} -> {target}")
    return errors


# ---------------------------------- main -------------------------------------


def convert_entry(input_path, args, math_font, output=None, title=None):
    """Convert a single SEP entry (URL / .html / .zip / directory) to an EPUB
    and return the output path. Raises ConversionError on failure (a batch
    run records it and moves on). Temp files/dirs are removed on the way
    out, success or not."""
    warnings_list.clear()
    ws = Workspace(input_path)
    try:
        return _convert_entry(ws, args, math_font, output, title)
    finally:
        ws.cleanup()
        for p in _temp_files:
            p.unlink(missing_ok=True)
        _temp_files.clear()


def _convert_entry(ws, args, math_font, output, title):
    main_doc = SourceDoc(ws.main, is_main=True)
    clean_doc(main_doc)
    meta = extract_metadata(main_doc, ws, override_title=title)
    log(f"title: {meta['title']}")
    log(f"authors: {', '.join(meta['authors']) or '(none found)'}")
    log(f"source: {meta['url']}")

    # discover supplementary local pages (notes.html, appendices …)
    docs = [main_doc]
    known = {main_doc.name}
    queue = [main_doc]
    while queue:
        d = queue.pop(0)
        for a in d.content.find_all("a", href=True):
            href = a["href"].strip()
            parsed = urlparse(href)
            if parsed.scheme or not parsed.path or parsed.path.startswith(".."):
                continue
            base = posixpath.basename(unquote(parsed.path))
            if not re.search(r"\.html?$", base, re.I) or base in known:
                continue
            f = (d.path.parent / unquote(parsed.path))
            if f.is_file():
                sd = SourceDoc(f)
                # two pages can share a slug ("leibniz-equivalence.html" and
                # "leibniz_equivalence.html" both exist in one entry): keep
                # the chapter files and start anchors distinct
                stems = {x.stem for x in docs}
                if sd.stem in stems:
                    n = 2
                    while f"{sd.stem}-{n}" in stems:
                        n += 1
                    sd.stem = f"{sd.stem}-{n}"
                clean_doc(sd)
                docs.append(sd)
                known.add(base)
                queue.append(sd)
                log(f"including supplementary page: {base}")

    id_map = collect_and_dedupe_ids(docs)
    rewrite_links(docs, id_map, meta["url"], known)
    image_assets = process_images(docs, ws, meta["url"])

    chapters = build_chapters(docs, meta)
    macros_tex, tag_side, tags_mode = collect_mathjax_config(docs, ws)
    run_math_pass(chapters, "svg" if args.svgmath else "mathml",
                  debug_dir=args.debug_dir, macros_tex=macros_tex,
                  tags=tags_mode)

    css_name = "style.css"
    id_to_file, id_renames, n_math, n_svg = finalize_chapters(
        chapters, css_name, meta["title"], tag_side=tag_side,
        base_url=meta["url"])

    # Don't embed the math font (or its @font-face CSS) when the entry has no
    # MathML at all, even if --mf was requested — it would just add dead
    # weight and an unused font reference.
    fallback_font = None
    if math_font and n_math == 0:
        math_font = None
        log("--mf: no math in this entry; skipping the embedded math font")
    elif math_font:
        # Adapt the math to the font (remap glyphs it lacks, de-stretch
        # operators it can't stretch). Any codepoint Latin Modern still lacks
        # is embedded from the bundled STIX Two Math fallback so --mf stays
        # self-contained; only a glyph absent from BOTH is reported.
        gaps = _fit_math_to_font(chapters, math_font)
        if gaps:
            fallback_font, covered, gaps = _cover_gaps(gaps)
            if covered:
                log(f"--mf: {len(covered)} glyph(s) absent from Latin Modern "
                    f"embedded from STIX Two Math (e.g. U+{covered[0]:04X})")
        if gaps:
            def _gn(c):
                try:
                    return unicodedata.name(chr(c))
                except ValueError:
                    return "?"
            warn(f"--mf: {len(gaps)} symbol(s) are in neither Latin Modern nor "
                 "STIX Two Math; they'll use the reader's fallback font: "
                 + ", ".join(f"U+{c:04X} ({_gn(c)})" for c in gaps))
        cps = _math_codepoints(chapters)
        sub = subset_math_font(math_font, cps, _mktemp(".woff2"))
        if sub:
            log(f"--mf: subset math font to {len(cps)} codepoints "
                f"({sub.stat().st_size // 1024} KB)")
            math_font = sub
    css_text = DEFAULT_CSS + (_mathfont_css(bool(fallback_font))
                              if math_font else "")
    nav_tree = build_nav_tree(chapters, main_doc.toc_struct, id_to_file, meta,
                              id_renames, {d.name: d.stem for d in docs})

    cover_path = None
    if not args.no_cover:
        bg = _resolve_asset(["cover-bg"])
        logo = _resolve_asset(["sep-logo"], exts=(".png",))
        cover_path = make_cover(meta, _mktemp(".png"),
                                bg_path=bg, logo_path=logo)

    if output:
        out = Path(output)
    else:
        author_str = ", ".join(meta["authors"]) if meta["authors"] else "Unknown"
        stem = safe_filename(f"{meta['title']} ({author_str})")
        out = Path("out") / (stem + ".epub")
    write_epub(out, meta, chapters, image_assets, css_text, css_name,
               nav_tree, cover_path, math_font=math_font,
               fallback_font=fallback_font)

    errors = self_check(out)
    log("")
    log(f"chapters: {len(chapters)}   MathML elements: {n_math}   "
        f"SVG: {n_svg}   images: {len(image_assets)}")
    if warnings_list:
        log(f"warnings: {len(warnings_list)}")
    if errors:
        log("SELF-CHECK FAILURES:")
        for e in errors[:30]:
            log("  " + e)
        raise ConversionError(f"self-check failed for {out}")
    log(f"OK -> {out}")
    return str(out)


def main():
    # Windows consoles often use a legacy codepage; never let a log line
    # with a math symbol crash the run
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(errors="replace")
        except Exception:
            pass

    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("input", help="a SEP entry URL, .html, .zip, directory, "
                    "or a .txt file of URLs (one per line) to batch-convert")
    ap.add_argument("-o", "--output")
    ap.add_argument("--svg", dest="svgmath", action="store_true",
                    help="render math as self-contained SVG instead of MathML")
    ap.add_argument("--mf", dest="mathfont", action="store_true",
                    help="embed the Latin Modern (Computer Modern) math font "
                         "for MathML, subset to the glyphs the entry uses "
                         "(incompatible with --svg)")
    ap.add_argument("--no-cover", action="store_true")
    ap.add_argument("--title")
    ap.add_argument("--debug-dir")
    args = ap.parse_args()

    if args.mathfont and args.svgmath:
        sys.exit("--mf embeds a font for MathML and is incompatible "
                 "with --svg (SVG math is self-contained, no font needed)")
    math_font = None
    if args.mathfont:
        if MATHFONT_PATH.is_file():
            math_font = MATHFONT_PATH
        else:
            warn(f"--mf: font not found at {MATHFONT_PATH}; skipping")

    if args.debug_dir:
        Path(args.debug_dir).mkdir(parents=True, exist_ok=True)

    # A plain-text file of links (one URL/path per line, '#' comments and
    # blank lines ignored) batch-converts every entry into out/.
    inp = Path(args.input)
    if inp.suffix.lower() == ".txt" and inp.is_file():
        targets = [ln.strip() for ln in
                   inp.read_text(encoding="utf-8", errors="replace").splitlines()]
        targets = [t for t in targets if t and not t.startswith("#")]
        if not targets:
            sys.exit(f"{args.input}: no links found (put one URL per line)")
        if args.output:
            warn("-o is ignored for a link list; each entry is named "
                 "automatically under out/")
        if args.title:
            warn("--title is ignored for a link list")
        log(f"batch: {len(targets)} entr{'y' if len(targets) == 1 else 'ies'} "
            f"from {args.input}")
        failed = []
        for i, t in enumerate(targets, 1):
            log("")
            log(f"===== [{i}/{len(targets)}] {t} =====")
            try:
                convert_entry(t, args, math_font)
            except KeyboardInterrupt:
                raise
            except Exception as e:               # noqa: BLE001
                warn(f"FAILED ({t}): {e}")
                failed.append(t)
        log("")
        log(f"batch complete: {len(targets) - len(failed)} succeeded, "
            f"{len(failed)} failed")
        for t in failed:
            log(f"  failed: {t}")
        sys.exit(1 if failed else 0)

    # single entry
    try:
        return convert_entry(args.input, args, math_font,
                             output=args.output, title=args.title)
    except RuntimeError as e:
        sys.exit(str(e))


if __name__ == "__main__":
    main()
