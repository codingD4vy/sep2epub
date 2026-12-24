# sep2epub — Stanford Encyclopedia of Philosophy → EPUB 3

Converts a SEP entry — given just its **URL**, or a saved HTML page / zip /
folder — into a clean, valid EPUB 3 with real math, working internal links,
embedded images, popup-ready endnotes, and full metadata. Built and tested
with the Readest reader in mind.

## What it does

- **Math.** All MathJax/TeX math (`\( \)`, `\[ \]`, `$$ $$`, AMS
  environments) is converted offline in a single MathJax 3 pass, so
  `\newcommand` macros defined in the entry's preamble work everywhere,
  including notes and appendices. Output is native **MathML**; pass
  `--svg` for self-contained SVG instead if MathML rendering ever
  disappoints, or `--mf` to embed the Latin Modern (Computer Modern)
  math font so MathML renders in the classic LaTeX look. The font is
  **subset to just the glyphs the entry actually uses**, so a lightly
  mathematical entry adds only tens of KB rather than the full ~380 KB face
  (and if the entry has no math at all, `--mf` embeds nothing). Correctness
  is never traded for size: the subset is verified after the fact, and if it
  is missing anything the entry needs — or `fonttools`/`brotli` aren't
  available — the complete font is embedded instead, so a book can never lose
  a glyph. A handful of symbols exist in no Computer Modern font (e.g. the
  C. I. Lewis strict-implication fish-hook ⥽); for those, just the needed
  glyphs are subset out of the bundled **STIX Two Math** and embedded too, so
  `--mf` stays self-contained and nothing falls back to the reader's fonts
  (a warning is printed only if a symbol is in neither font). Not for use with
  `--svg`. The original TeX is preserved in each
  formula's `alttext`. Tagged/numbered equations are restructured
  (`mlabeledtr` → `mtr` + trailing label cell) because MathML Core renderers
  don't draw `mlabeledtr` labels. Two more MathML Core gaps are worked
  around: the `columnalign` of an `align` block — the shared edge that lines
  a rule list up, or that holds the `=` signs of a two-column
  `lhs & = rhs` block in a column — is dropped by MathML Core, so those
  rows come out centred and ragged in Blink-based readers (Readest,
  anything on WebView2) while Firefox-based ones (EPUBReader) are fine;
  the alignment is re-applied per cell with CSS. The same treatment covers
  the other things MathML Core simply doesn't draw: the rules of a TeX
  `array` (`\hline`, `|` columns) and `menclose` (boxes, Fitch-style proof
  bars) become CSS borders; `mathvariant` on letters and digits becomes the
  real Unicode math alphabet (so `\mathcal{L}`, `\mathbb{R}`, `\mathfrak{A}`
  render) and on punctuation becomes CSS; a `\\` at the top level of a
  formula splits it into one `<math>` per line; `\ref`/`\eqref` become real
  links; and the operator spacing MathML Core adds at a formula's edges
  (where TeX has none, so a lone `∧` or a trailing comma floated away from
  its neighbours) is zeroed. Every display equation sits in a block scroll
  box, so a wide one scrolls sideways instead of being clipped. Anything
  MathJax could not typeset (an undefined macro, a TeX error in the entry)
  is shown in red exactly as on the SEP page, and counted in a warning. The
  MathML also ships without MathJax's pretty-printing indentation, since a
  reader that puts `white-space: pre-wrap` on `<math>` (older Readest did,
  with `!important`) renders every newline and indent as real space,
  pulling `cases` rows apart and stretching their braces. In SVG mode
  (and for the proof trees that are always SVG) glyphs are inlined as
  paths rather than `<use>` references, because Readest's HTML sanitizer
  strips `<use>` and left every proof tree empty. An HTML `<sup>`/`<sub>`
  written around a
  formula (SEP sometimes writes `true<sup>\(\calI\)</sup>` instead of TeX
  `^`) is folded into the MathML itself, since readers otherwise break the
  line around the nested `<math>`. Inline math is also glued to the few
  characters written against it, because a formula is an atomic inline box
  that engines will happily break away from them: without it a tag like
  `(∗1)` splits as `(∗` / `1)` in a narrow label column, and a formula gets
  separated from its trailing comma.
- **Structure.** The main text is split into one chapter per top-level
  section, preceded by a title page and the
  preamble, followed by Bibliography, Other Internet Resources, Related
  Entries, and any supplementary pages (notes, appendices — discovered by
  following local links recursively). Content SEP leaves outside its named
  divs is kept in place: the Acknowledgments that close half of all entries,
  a "Further Reading" div, a last section that sits after `#main-text`.
  SEP's own table of contents drives a properly nested EPUB navigation
  document (plus NCX for older readers), including its entries for
  supplementary pages; a supplement not listed there is titled from its own
  heading.
- **Links.** Internal anchors are de-duplicated and rewritten across chapter
  files; links to notes get `epub:type="noteref"` so capable readers show
  them as popups (a note whose anchor is the number itself is re-anchored on
  its paragraph, so the popup shows the whole note); links to other SEP
  entries and any other relative links are absolutized to plato.stanford.edu
  so they open in a browser. A link to an anchor the entry never defines
  (SEP has a dozen such) becomes a link to the online page, with a warning,
  rather than a broken fragment.
- **Images.** Local images are embedded (so are the odd `<video>`/`<audio>`
  of a supplement). If a file is missing (e.g. you uploaded only the bare
  HTML), it is replaced by a web link to the original and a warning is
  printed.
- **Metadata & cover.** Title, authors, publication/revision dates,
  copyright, source URL, and publisher are extracted from the entry. A
  Springer-style cover is generated (Pillow) using the bundled **Inter**
  font: a large title and author set in the upper region, a justified
  "Stanford Encyclopedia of Philosophy" mark in the bottom-right, and a
  per-article colour (deterministically seeded from the title, so a given
  entry is always the same colour). Drop an image at `assets/cover-bg.*` and
  a logo at `assets/sep-logo.png` to composite a duotone-tinted photo behind
  the type; otherwise a gradient is used. The EPUB identifier is a stable
  UUID derived from the entry URL, so
  re-converting an entry updates the same book in your library instead of
  duplicating it.
- **Output.** By default the file is written to `out/` and named
  `{Title} ({Authors}).epub`; override the whole path with `-o`.
- **Validity.** A structural self-check runs after every build (XML
  well-formedness, manifest completeness, internal link resolution).
  Output validates cleanly under EPUBCheck 5 in both MathML and SVG modes;
  HTML 4 leftovers in older entries (`<font>`, `<center>`, `<tt>`…) are
  rewritten as styled spans. An empty element is never written as `<td/>`
  or `<span/>`: a reader that runs chapters through an HTML parser
  (Readest sanitises every section with DOMPurify) would take that for an
  opening tag and nest the rest of the row or section inside it — which
  is what broke empty table cells, anchors and equation-number columns in
  Readest before.

## Requirements

- Python 3.10+ with `beautifulsoup4`, `html5lib`, `lxml`, `Pillow` (cover),
  and `fonttools` + `brotli` (subsetting the `--mf` math font)
- Node.js 18+ — that's it. The full MathJax engine is bundled into the
  committed `tex2math.bundle.js`, so **no `npm install` is required to run**.
  (You only need `npm install` + `npm run build` if you want to rebuild the
  bundle from `tex2math.js`.)

## Usage

```
python3 s2e.py INPUT [-o OUTPUT.epub] [options]
```

`INPUT` may be:

- the **URL** of a live SEP entry, e.g.
  `https://plato.stanford.edu/entries/logic-algebraic-propositional/` —
  the page, its images, and any supplementary pages are downloaded
  automatically (the easiest option, ideal for bulk conversions);
- a single `.html` file;
- a `.zip` of the entry directory (includes images and notes);
- an unpacked directory; or
- a **`.txt` file listing one URL (or path) per line** — every entry is
  converted in turn into `out/`, named automatically. Blank lines and lines
  starting with `#` are ignored, and one entry failing doesn't stop the rest
  (a summary of any failures is printed at the end). Ideal for bulk jobs:

  ```
  python3 s2e.py entries.txt --mf
  ```

| Option | Effect |
| --- | --- |
| `-o FILE` | output path (default: `out/{Title} ({Authors}).epub`) |
| `--svg` | render math as self-contained SVG instead of native MathML |
| `--mf` | embed the Latin Modern (Computer Modern) math font for MathML, subset to just the glyphs the entry uses (tens of KB typically; nothing when the entry has no math; incompatible with `--svg`) |
| `--no-cover` | skip the generated cover |
| `--title TITLE` | override the detected title |
| `--debug-dir DIR` | dump intermediate HTML for inspection |

### Offline inputs

If you prefer not to hit the network, download the whole entry directory, e.g.:

```
wget -r -np -k -p https://plato.stanford.edu/entries/ENTRY-NAME/
```

then zip the `entries/ENTRY-NAME` folder and feed the zip to the script.
A plain "Save page as HTML" also works; images and notes then fall back to
web links.

## Files

- `s2e.py` — the converter (Python; orchestrates everything)
- `tex2math.bundle.js` — self-contained offline TeX→MathML/SVG pass with
  MathJax bundled in; invoked automatically by `s2e.py` (needs only
  Node, no `node_modules`)
- `tex2math.js` — the unbundled source for the math pass; `npm run build`
  regenerates `tex2math.bundle.js` from it
- `package.json` — build-only dependencies (`mathjax-full`, `esbuild`) and
  the `build` script
- `assets/` — bundled `fonts/Inter.ttf` (cover, OFL),
  `fonts/latinmodern-math.woff2` (the `--mf` math font, GUST/OFL), and
  `fonts/STIXTwoMath-Regular.woff2` (comprehensive `--mf` fallback, OFL —
  only the glyphs Latin Modern lacks are subset out of it into a book),
  plus optional `cover-bg.*` and `sep-logo.png` you supply

URL downloading uses only the Python standard library — no extra packages
beyond those above.
