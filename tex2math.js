#!/usr/bin/env node
/*
 * tex2math.js — convert all TeX math in an HTML page to MathML (default) or SVG.
 *
 * Usage:  node tex2math.js input.html [--svg] > output.html
 *
 * - Finds \( ... \), \[ ... \], $$ ... $$ and bare AMS environments,
 *   exactly like SEP's own MathJax configuration.
 * - \newcommand / \def definitions persist across the whole document,
 *   so macros defined in an entry's preamble work in later sections.
 * - MathML output carries alttext with the original TeX for accessibility.
 */

'use strict';

const fs = require('fs');

const argv = process.argv.slice(2);
const inputFile = argv.filter((a) => !a.startsWith('--'))[0];
const useSVG = argv.includes('--svg');
// Equation numbering, passed through from the entry's MathJax config
// (--tags=ams|all|none). Default is none: most SEP entries don't number, but
// those that set `equationNumbers: { autoNumber: "AMS" }` (and \ref/\eqref the
// results) need 'ams' or their references render as "(???)".
const tagsArg = (argv.find((a) => a.startsWith('--tags=')) || '').slice(7);
const tags = ['ams', 'all', 'none'].includes(tagsArg) ? tagsArg : 'none';

if (!inputFile) {
  process.stderr.write('usage: node tex2math.js input.html [--svg] [--tags=ams|all|none] > output.html\n');
  process.exit(2);
}

const htmlfile = fs.readFileSync(inputFile, 'utf8');

const { mathjax } = require('mathjax-full/js/mathjax.js');
const { TeX } = require('mathjax-full/js/input/tex.js');
const { liteAdaptor } = require('mathjax-full/js/adaptors/liteAdaptor.js');
const { RegisterHTMLHandler } = require('mathjax-full/js/handlers/html.js');
const { AllPackages } = require('mathjax-full/js/input/tex/AllPackages.js');
const { STATE } = require('mathjax-full/js/core/MathItem.js');

const adaptor = liteAdaptor();
RegisterHTMLHandler(adaptor);

// Proof trees (bussproofs) can't be serialised to MathML — the extension
// needs a visual output jax with getBBox(). When an entry uses them we switch
// to a MIXED mode: the proof trees are rendered as SVG (which works), while
// every other formula is still emitted as MathML. bussproofs is dropped only
// in pure-MathML mode, where it would just error.
const PROOF_RE = /\\(?:begin\{prooftree\}|(?:Axiom|UnaryInf|BinaryInf|TrinaryInf|QuinaryInf)C?|RightLabel|LeftLabel|fCenter)/;
const mixed = !useSVG && PROOF_RE.test(htmlfile);

const packages = (useSVG || mixed)
  ? AllPackages
  : AllPackages.filter((p) => p !== 'bussproofs');
const tex = new TeX({
  packages,
  inlineMath: [['\\(', '\\)']],
  displayMath: [['\\[', '\\]'], ['$$', '$$']],
  processEscapes: true,
  processEnvironments: true,
  // Numbering follows the entry's own config (see --tags above). Default
  // 'none' matches the many entries that don't number; 'ams' is used by those
  // that opt in, so their \ref/\eqref resolve instead of showing "(???)".
  tags,
});

const docOptions = {
  InputJax: tex,
  skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code'],
};

let html; // assigned below; closures reference it lazily

// Serialise one math item's tree to a MathML node (keeping the TeX as alttext).
const makeMmlRenderer = () => {
  const { SerializedMmlVisitor } =
    require('mathjax-full/js/core/MmlTree/SerializedMmlVisitor.js');
  const visitor = new SerializedMmlVisitor();
  return (math) => {
    const mml = visitor.visitTree(math.root, html);
    const node = adaptor.firstChild(adaptor.body(adaptor.parse(mml, 'text/html')));
    if (node && math.math) adaptor.setAttribute(node, 'alttext', math.math);
    math.typesetRoot = node;
  };
};

if (useSVG) {
  const { SVG } = require('mathjax-full/js/output/svg.js');
  docOptions.OutputJax = new SVG({ fontCache: 'none', exFactor: 0.5 });
  html = mathjax.document(htmlfile, docOptions);
} else if (mixed) {
  // SVG output jax so bussproofs can measure; after it typesets, swap every
  // non-proof-tree result back to MathML, leaving the proof trees as SVG.
  const { SVG } = require('mathjax-full/js/output/svg.js');
  docOptions.OutputJax = new SVG({ fontCache: 'none', exFactor: 0.5 });
  const renderMML = makeMmlRenderer();
  docOptions.renderActions = {
    mmlify: [STATE.TYPESET + 1, (doc) => {
      for (const math of doc.math) {
        if (PROOF_RE.test(math.math || '')) {
          if (math.typesetRoot && math.math) {
            adaptor.setAttribute(math.typesetRoot, 'alttext', math.math);
          }
        } else {
          renderMML(math);
        }
      }
    }],
  };
  html = mathjax.document(htmlfile, docOptions);
} else {
  const renderMML = makeMmlRenderer();
  docOptions.renderActions = {
    // Replace the standard typeset action with MathML serialization.
    typeset: [
      STATE.TYPESET,
      (doc) => { for (const math of doc.math) renderMML(math); },
      (math) => renderMML(math),
    ],
  };
  html = mathjax.document(htmlfile, docOptions);
}

html.render();

process.stdout.write(
  (adaptor.doctype(html.document) || '<!DOCTYPE html>') + '\n' +
  adaptor.outerHTML(adaptor.root(html.document)) + '\n'
);
