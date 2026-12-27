// The pages of "How we measure progress": CentiCOLON (code), CentiLEAN (lemmas), and the loop from a statement to a working thing.
// Words: lean/measures.json. The proofs: lean/CentiColon/Core.lean and lean/CentiLean/Core.lean. The measured history:
// research/lean/centicolon-measured.md. CentiLEAN's own page keeps its measured runs (scripts/site-pages.mjs); this file adds what
// it is for, where it comes from, and the engine it resembles.
import { esc, read, shell } from './site-lib.mjs';

let words = null;
export const measureWords = () => (words ??= JSON.parse(read('lean/measures.json')));
export const measurePages = () => measureWords().pages.map((p) => p.href);
const list = (xs) => `<ul>${xs.map((x) => `<li>${esc(x)}</li>`).join('')}</ul>`;
const paras = (xs) => xs.map((x) => `<p>${esc(x)}</p>`).join('\n');
const count = (file, re) => (read(file).match(re) ?? []).length;

function around(current) {
  const W = measureWords();
  return `<nav class="onpage" aria-label="${esc(W.title)}">${W.pages.map((p) => (p.href === current ? `<span aria-current="page">${esc(p.title)}</span>` : `<a href="${p.href}">${esc(p.title)}</a>`)).join('')}</nav>`;
}

// What the Lean models hold, counted from the files so that the page cannot drift from them.
export function leanCounts() {
  const cc = 'lean/CentiColon/Core.lean', cl = 'lean/CentiLean/Core.lean';
  return {
    colon: { theorems: count(cc, /^theorem /gm), examples: count(cc, /^example/gm), lines: read(cc).split('\n').length },
    lean: { theorems: count(cl, /^theorem /gm), examples: count(cl, /^example/gm), lines: read(cl).split('\n').length },
  };
}
const src = (path, label) => `<a href="https://github.com/8007342/lean/blob/main/${path}">${esc(label ?? path)}</a>`;

export function centicolonPage() {
  const W = measureWords(), C = W.centicolon, n = leanCounts().colon;
  const body = `<main id="main">
<p class="kicker">${esc(W.title)}</p><h1>CentiCOLON</h1>
<p class="lead">${esc(C.lead)}</p>
<nav class="onpage" aria-label="On this page"><a href="#what">What it counts</a><a href="#proved">Proved in Lean</a><a href="#refuted">Refuted</a><a href="#assumed">Assumed</a><a href="#measured">Measured</a><a href="#here">Here</a></nav>
<h2 id="what">What it counts</h2>
${paras(C.what)}
<h2 id="proved">What Lean proves about it</h2>
<p>The model is ${src('lean/CentiColon/Core.lean')}: ${n.lines} lines of core Lean, ${n.theorems} theorems and ${n.examples} compiled examples, with no gap and only the three standard axioms. It follows the informal model written from the methodology and the code, and the fixed-point section of the methodology's own mathematics.</p>
${list(C.proved)}
<h2 id="refuted">What Lean refutes</h2>
<p>Each of these is a naive claim, and a state of two to five obligations where it fails, compiled and checked.</p>
${list(C.refuted)}
<p><strong>A defect found by the proof.</strong> ${esc(C.found)}</p>
<h2 id="assumed">What it has to assume</h2>
${list(C.assumed)}
<h2 id="measured">How it went when it was used</h2>
${list(C.measured)}
<p class="small">From the history of the Tillandsias repository, with a source for every number: ${src('research/lean/centicolon-measured.md')}. Measured there, not here.</p>
<h2 id="here">How we use it here</h2>
<p>${esc(C.uses)} <a href="/centilean/">CentiLEAN</a> says how.</p>
${around('/centicolon/')}
</main>`;
  return shell({ title: 'CentiCOLON · How we measure progress', description: C.lead, current: '/centicolon/', body });
}

export function statementPage() {
  const W = measureWords(), S = W.statement;
  const body = `<main id="main">
<p class="kicker">${esc(W.title)}</p><h1>From a statement to a working thing</h1>
<p class="lead">${esc(S.lead)}</p>
<h2 id="loop">The loop</h2>
<ol>${S.loop.map((x) => `<li>${esc(x)}</li>`).join('')}</ol>
<h2 id="proves">What Lean proves about the loop</h2>
<p>${esc(S.proves)} The theorem is <code>cycle_bound</code> in ${src('lean/CentiColon/Core.lean')}; its counterexample, a residual that never rises and never falls, is beside it.</p>
<h2 id="doesnot">What it does not prove</h2>
${list(S.doesnot)}
<h2 id="here">Here</h2>
<p>${esc(S.here)} See <a href="/centicolon/">CentiCOLON</a> and <a href="/centilean/">CentiLEAN</a>.</p>
${around('/measures/statement-to-tool/')}
</main>`;
  return shell({ title: 'From a statement to a working thing · How we measure progress', description: S.lead, current: '/measures/statement-to-tool/', body });
}

// The new top of CentiLEAN's page: what it is for, where it comes from, and the engine it resembles.
export function centileanTop() {
  const W = measureWords(), L = W.centilean, n = leanCounts().lean;
  return `<p>${esc(L.lead)}</p>
<h2 id="for">What it is for</h2>
${list(L.uses)}
<h2 id="origin">Where it comes from</h2>
${paras(L.origin)}
<p>Its own model, ${src('lean/CentiLean/Core.lean')}, has ${n.theorems} theorems and ${n.examples} compiled examples; the model of its parent is on <a href="/centicolon/">the CentiCOLON page</a>.</p>
<h2 id="engine">The engine it resembles</h2>
${L.engine.map((x) => Array.isArray(x) ? list(x) : paras([x])).join('\n')}`;
}
export const centileanAround = () => around('/centilean/');

export const measureSection = () => [
  ['site/centicolon/index.html', centicolonPage()],
  ['site/measures/statement-to-tool/index.html', statementPage()],
];
