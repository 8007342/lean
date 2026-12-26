// The pages of the workbench "Fermat's margin": proving with the books of 1637 (plan/fermat-margin.md).
// Words: lean/fermat-margin.json. Numbers: lean/FermatEra/status.json, written by `lua scripts/fermat_status.lua` from Lean and the
// judges. The observations: the tables of research/lean/fermat-observations.md. Nothing here is invented per build.
import { scene } from './characters.mjs';
import { esc, read, picture, shell } from './site-lib.mjs';

let words = null, status = null;
export const fermatWords = () => (words ??= JSON.parse(read('lean/fermat-margin.json')));
const fermatStatus = () => (status ??= JSON.parse(read('lean/FermatEra/status.json')));
export const fermatPages = () => fermatWords().pages.map((p) => p.href);

const paras = (list) => list.map((t) => `<p>${esc(t)}</p>`).join('\n');
// Markdown of the research file, inline only: `code`, **bold**, *italic*. Everything else is escaped.
export const inline = (s) => esc(s).replace(/`([^`]+)`/g, '<code>$1</code>').replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>').replace(/\*([^*]+)\*/g, '<em>$1</em>');
const pct = (a, b) => (b ? `${Math.round((100 * a) / b)} %` : '–');

// The chosen picture of a page (lean/art/pictures.json), or the drawing that stands in for it.
function top(pg, kicker, title) {
  const pic = picture(pg.picture, '(min-width:50rem) 48rem, 100vw');
  const head = `<p class="kicker">${esc(kicker)}</p><h1>${esc(title)}</h1>`;
  return pic ? `<figure class="scene">${pic}</figure><div class="under">${head}</div>` : `${head}\n${scene(pg.scene)}`;
}
// Links between the pages of the workbench, under each.
function around(current) {
  const W = fermatWords();
  return `<nav class="onpage" aria-label="${esc(W.title)}">${W.pages.map((p) => (p.href === current ? `<span aria-current="page">${esc(p.title)}</span>` : `<a href="${p.href}">${esc(p.title)}</a>`)).join('')}</nav>`;
}
const asOf = () => { const S = fermatStatus(); return `<p class="small">Measured on ${esc(S.asOf)} at commit <code>${esc(S.commit)}</code> with <code>lua scripts/fermat_status.lua</code>.</p>`; };
const page = (href, title, description, body) => shell({ title: `${title} · ${fermatWords().title}`, description, current: href, body: `<main id="main">\n${body}\n${around(href)}\n</main>` });
const at = (href) => fermatWords().pages.find((p) => p.href === href);

const STATE = { done: 'Done', begun: 'Begun', half: 'Half done', 'not started': 'Not started' };
export function overview() {
  const W = fermatWords(), O = W.overview, S = fermatStatus();
  const steps = O.steps.map((s) => `<tr><td><a href="${s.href}">${esc(s.name)}</a></td><td class="st-${s.state.replace(' ', '-')}">${esc(STATE[s.state] ?? s.state)}</td><td>${esc(s.text)}</td></tr>`).join('\n');
  const v = S.judges.vote, c = S.calibration;
  return page('/fermat-margin/', W.title, O.lead, `${top(at('/fermat-margin/'), 'A workbench', W.title)}
<p class="lead">${esc(O.lead)}</p>
<h2 id="how">How</h2>
${paras(O.how)}
<h2 id="honest">What this can and cannot show</h2>
${paras(O.honest)}
<h2 id="steps">Where it stands</h2>
<div class="scroll"><table><thead><tr><th>Step</th><th>State</th><th>What</th></tr></thead><tbody>
${steps}
</tbody></table></div>
<ul>
<li>The library: <strong>${S.library.length}</strong> statements; Lean accepts <strong>${S.fidelity.checks}</strong> checks of their fidelity${S.fidelity.accepted ? '' : ' <strong>(not all accepted)</strong>'}.</li>
<li>The calibration ${c.passes ? 'passes' : '<strong>fails</strong>'} the checker: ${c.constants} pieces of Lean and Mathlib, all allowed. The same proof before the library: ${c.original_forbidden} forbidden.</li>
<li>The blind proof, by an agent that never saw ours, ${c.blind?.passes ? `passes too: ${c.blind.constants} pieces, all allowed` : '<strong>does not pass</strong>'}.</li>
<li>The judges together catch <strong>${v.caught} of ${v.unfaithful}</strong> planted mistakes and wrongly flag <strong>${v.faithful - v.passed} of ${v.faithful}</strong> faithful statements.</li>
</ul>
${asOf()}`);
}

export function library() {
  const W = fermatWords(), L = W.library, S = fermatStatus();
  const mark = (n, need) => (need === 0 ? '–' : n >= need ? 'yes' : `<strong>${n} of ${need}</strong>`);
  const rows = S.library.map((s) => `<tr><td><code>${esc(s.name)}</code></td><td>${s.says ? inline(s.says) : '<span class="small">No description in the Lean file.</span>'}</td><td>${s.hypotheses}</td><td>${mark(s.nonvacuous, s.hypotheses ? 1 : 0)}</td><td>${mark(s.needed, s.hypotheses)}</td><td>${s.book ? 'yes' : '<strong>none</strong>'}</td></tr>`).join('\n');
  const books = L.books.map((b) => `<li><a href="${esc(b.url)}">${esc(b.name)}</a>, ${esc(b.year)}. ${esc(b.note)}</li>`).join('\n');
  return page('/fermat-margin/library/', 'The books Fermat had', L.lead, `${top(at('/fermat-margin/library/'), W.title, 'The books Fermat had')}
<p class="lead">${esc(L.lead)}</p>
<h2 id="books">The books</h2>
<ul>${books}</ul>
<p class="small">All are public scans on archive.org. The full list, with what was confirmed and what was not, is <code>research/lean/fermat-era-library.md</code>.</p>
<h2 id="statements">The statements</h2>
<div class="scroll"><table><thead><tr>${L.columns.map((c) => `<th>${esc(c)}</th>`).join('')}</tr></thead><tbody>
${rows}
</tbody></table></div>
<p class="small">The checks are Lean theorems in <code>lean/LeanBoard/FermatEra/Fidelity/Books.lean</code>; how they work is on <a href="/fermat-margin/judges/">the page of the judges</a>.</p>
<h2 id="caveats">What to keep in mind</h2>
${paras(L.caveats)}
${asOf()}`);
}

// Fermat's descent, beside the calibration: the picture if the operator chose one (lean/art/pictures.json), else nothing.
function descentPicture() {
  const pic = picture('fermat-margin-descent', '(min-width:50rem) 40rem, 100vw', true);
  return pic ? `<figure class="scene">${pic}<figcaption class="small">Infinite descent: every step is smaller than the one above it, so the staircase reaches the floor.</figcaption></figure>` : '';
}

export function checker() {
  const W = fermatWords(), C = W.checker, c = fermatStatus().calibration;
  return page('/fermat-margin/checker/', 'A checker that refuses modern mathematics', C.lead, `${top(at('/fermat-margin/checker/'), W.title, 'A checker that refuses modern mathematics')}
<p class="lead">${esc(C.lead)}</p>
<h2 id="list">What is on the list</h2>
<dl>${C.parts.map((p) => `<dt>${esc(p.name)}</dt><dd>${esc(p.text)}</dd>`).join('')}</dl>
<h2 id="calibration">The calibration: Fermat’s own case</h2>
<p>Fermat proved that x⁴ − y⁴ is never a square, by infinite descent: a solution would give a smaller one, and so on for ever, which whole numbers cannot do. That gives the exponent 4. Our Lean proof of it used ${c.original_forbidden} modern pieces: Mathlib’s Pythagorean triples and its strong induction. Rewritten to use the library’s right triangles and descent, it ${c.passes ? 'passes' : '<strong>does not pass</strong>'}: ${c.constants} pieces in all, ${c.plumbing} of them plumbing and ${c.library} from the library.</p>
${descentPicture()}
<p>Then the blind test. An agent that had not seen our proof was given the statement, the library, the list of the period and the checker, and nothing else. It wrote a new proof of 216 lines, by Fermat's descent, which passes: 344 pieces, 103 of them plumbing and 5 from the library, and only the three standard axioms. It found nothing missing from the library. What it learned about the list: <code>nlinarith</code> leaves lemmas of a later age behind it, and <code>linarith</code> is safe only for strict inequalities and equalities. The proof is <code>lean/LeanBoard/FermatEra/Calibration/Blind.lean</code>.</p>
<h2 id="limits">Its limits</h2>
${paras(C.limits)}
<p class="small">The checker is <code>lean/EraCheck.lean</code> with <code>scripts/era_check.lua</code>; its list is <code>lean/FermatEra/allowlist.txt</code>; its tests are <code>lua scripts/era_check.test.lua</code>.</p>
${asOf()}`);
}

export function judges() {
  const W = fermatWords(), J = W.judges, S = fermatStatus().judges;
  const order = { lean: 0, model: 1, cloud: 2 };
  const rows = [...S.rows].sort((a, b) => order[a.kind] - order[b.kind] || a.judge.localeCompare(b.judge)).map((r) => `<tr><td>${esc(J.names[r.judge] ?? r.judge)}</td><td>${r.caught} of ${r.unfaithful}</td><td>${r.faithful - r.passed} of ${r.faithful}</td><td>${r.kind === 'cloud' ? '–' : `${r.seconds} s`}</td></tr>`).join('\n');
  const v = S.vote;
  // The second set (scripts/judge.lua --set codex): a table of its own. Abstentions are shown, because one counts as "not flagged".
  const C = fermatStatus().judges_codex;
  const second = C?.rows.length ? `<h2 id="codex">A second set, written by Codex</h2>
<p>These ${C.items} statements were written by another family of models. They are measured apart; no number above includes them. A judge that cannot decide abstains, and an abstention flags nothing, so few false alarms say little here.${C.rows.every((r) => r.kind === 'lean') ? ' Only the judges that use Lean alone have read this set so far.' : ''}</p>
<div class="scroll"><table><thead><tr><th>Judge</th><th>Mistakes caught</th><th>Faithful ones wrongly flagged</th><th>Abstained</th><th>Time for ${C.items}</th></tr></thead><tbody>
${C.rows.map((r) => `<tr><td>${esc(J.names[r.judge] ?? r.judge)}</td><td>${r.caught} of ${r.unfaithful}</td><td>${r.faithful - r.passed} of ${r.faithful}</td><td>${r.abstain} of ${C.items}</td><td>${r.kind === 'cloud' ? '–' : `${r.seconds} s`}</td></tr>`).join('\n')}
</tbody></table></div>
` : '';
  return page('/fermat-margin/judges/', 'Does the Lean say what the book says?', J.lead, `${top(at('/fermat-margin/judges/'), W.title, 'Does the Lean say what the book says?')}
<p class="lead">${esc(J.lead)}</p>
<h2 id="lean">What Lean can check</h2>
<p>${esc(J.lean)}</p>
<h2 id="bench">The bench of judges</h2>
<p>${esc(J.bench)}</p>
<div class="scroll"><table><thead><tr><th>Judge</th><th>Mistakes caught</th><th>Faithful ones wrongly flagged</th><th>Time for ${S.items}</th></tr></thead><tbody>
${rows}
<tr><td><strong>All ${v.models} model judges agree, or Lean refutes</strong></td><td><strong>${v.caught} of ${v.unfaithful}</strong></td><td><strong>${v.faithful - v.passed} of ${v.faithful}</strong></td><td>–</td></tr>
</tbody></table></div>
<p class="small">Caught: ${pct(v.caught, v.unfaithful)} for the vote. The set, the harness and every verdict are in <code>lean/FermatEra/judge/</code> and <code>scripts/judge.lua</code>.</p>
<h2 id="learned">What it shows</h2>
<ul>${J.findings.map((f) => `<li>${esc(f)}</li>`).join('')}</ul>
${second}${asOf()}`);
}

// The tables of the research file: rows of `| a | b |` under a heading, as arrays of cells.
export function mdTable(md, heading) {
  const start = md.indexOf(`\n## ${heading}`);
  if (start < 0) throw new Error(`research/lean/fermat-observations.md: no section "${heading}"`);
  const rest = md.slice(start + 1), end = rest.indexOf('\n## ', 3);
  const lines = (end < 0 ? rest : rest.slice(0, end)).split('\n').filter((l) => l.startsWith('|'));
  const cells = (l) => l.slice(1, -1).split(' | ').map((c) => c.trim());
  return { head: cells(lines[0]), rows: lines.slice(2).map(cells) };
}

export function observations() {
  const W = fermatWords(), O = W.observations;
  const md = read('research/lean/fermat-observations.md');
  const table = (t, keep) => `<div class="scroll"><table><thead><tr>${keep.map((i) => `<th>${inline(t.head[i])}</th>`).join('')}</tr></thead><tbody>
${t.rows.map((r) => `<tr>${keep.map((i) => `<td>${inline(r[i] ?? '')}</td>`).join('')}</tr>`).join('\n')}
</tbody></table></div>`;
  const t1 = mdTable(md, 'Table 1. The 48 Observations'), t2 = mdTable(md, 'Table 2. Claims in the letters');
  return page('/fermat-margin/observations/', 'Fermat’s 48 observations', O.lead, `${top(at('/fermat-margin/observations/'), W.title, 'Fermat’s 48 observations')}
<p class="lead">${esc(O.lead)}</p>
<p class="small">Marks: [O] the source itself was opened; [L] checked in the local Mathlib; [W] from Wikipedia; Inf: our own inference, not found in a source.</p>
<h2 id="observations">The observations (${t1.rows.length})</h2>
${table(t1, [0, 1, 2, 3, 4, 6, 7])}
<h2 id="letters">Claims in the letters</h2>
${table(t2, t2.head.map((_, i) => i))}
<p class="small">${esc(O.note)}</p>`);
}

export const fermatSection = () => [
  ['site/fermat-margin/index.html', overview()],
  ['site/fermat-margin/library/index.html', library()],
  ['site/fermat-margin/checker/index.html', checker()],
  ['site/fermat-margin/judges/index.html', judges()],
  ['site/fermat-margin/observations/index.html', observations()],
];
