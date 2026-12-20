// Writes one static page per problem into web/, which `flutter build web` copies as it is.
//
//   node scripts/build-pages.mjs           write the pages
//   node scripts/build-pages.mjs --check   fail if the committed pages are out of date
//
// The output is committed, because the deploy build has no Lean and may lack the git history that
// the snapshots come from. Node, not Lua: the maths (Temml) and Lean colouring (Shiki) need it.
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHighlighter } from 'shiki';
import temml from 'temml';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const REPO = 'https://github.com/8007342/lean';
const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const git = (...a) => execFileSync('git', ['-C', ROOT, ...a], { encoding: 'utf8' });
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const math = (tex, displayMode = false) => temml.renderToString(tex, { displayMode, throwOnError: true });
const num = (n) => n.toLocaleString('en-US');
const day = (iso) => new Date(iso).toLocaleDateString('en-GB', { day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' });

// What a page says about trust. Fixed sentences, so that no page can claim too much.
export function trust(p) {
  const out = [];
  const level = p.check?.level;
  out.push({ ok: null, text: 'Known result. It was not first proved here.', more: p.known });
  if (level === 'kernel-checked') {
    out.push({ ok: true, text: `The Lean kernel accepted a proof here on ${day(p.check.checkedAt)}.`, more: 'It proves the Lean statement below, using only Lean’s three standard axioms.' });
  } else if (level === 'stale') {
    out.push({ ok: false, text: 'Not counted as proved here: its files changed since the last check.' });
  } else if (level) {
    out.push({ ok: false, text: 'Not proved here.', more: level === 'has-sorry' ? 'The proof still has gaps.' : `The check did not accept it: ${p.check.reason}.` });
  } else {
    out.push({ ok: false, text: 'Not proved here.', more: 'Nobody has started on it here yet.' });
  }
  if (level) {
    out.push(p.review
      ? { ok: true, text: `A human proof-read the Lean statement on ${day(p.review.date)}.` }
      : { ok: false, text: 'No human has proof-read this yet.', more: 'Lean checks the proof, not whether the Lean statement says what the problem means. Only a person can confirm that.' });
  }
  return out;
}

const LEAN = { langs: ['lean4'], themes: ['github-light', 'github-dark'] };
let shiki;
const lean = (code) => shiki.codeToHtml(code.trimEnd(), { lang: 'lean4', themes: { light: 'github-light', dark: 'github-dark' }, defaultColor: false })
  .replace('<pre ', '<pre role="region" aria-label="Lean code" ');

function prose(text) {
  return text.split(/(\$\$[\s\S]+?\$\$|\$[^$]+\$)/).map((t) =>
    t.startsWith('$$') ? math(t.slice(2, -2), true) : t.startsWith('$') ? math(t.slice(1, -1)) : esc(t)).join('');
}

const FIGURES = {
  sectors: `<figure><svg viewBox="0 0 320 186" role="img" aria-label="A half circle of radius 1 above the point p, cut into three slices of 60 degrees, with one arrow in each slice.">
<path class="s1" d="M160 160 L280 160 A120 120 0 0 0 220 56.1 Z"/><path class="s2" d="M160 160 L220 56.1 A120 120 0 0 0 100 56.1 Z"/><path class="s3" d="M160 160 L100 56.1 A120 120 0 0 0 40 160 Z"/>
<g class="arrow"><path d="M160 160 L264 100"/><path d="M160 160 L170.5 40.5"/><path d="M160 160 L56 100"/></g>
<g class="dot"><circle cx="160" cy="160" r="5"/><circle cx="264" cy="100" r="5"/><circle cx="170.5" cy="40.5" r="5"/><circle cx="56" cy="100" r="5"/></g>
<text x="160" y="180" text-anchor="middle">p</text><text x="290" y="164">0°</text><text x="224" y="50">60°</text><text x="96" y="50" text-anchor="end">120°</text><text x="30" y="164" text-anchor="end">180°</text></svg>
<figcaption>At most one arrow fits in each slice.</figcaption></figure>`,
};

function explanation(id, anchors) {
  const path = `lean/explain/${id}.md`;
  if (!existsSync(join(ROOT, path))) return '<p>No explanation has been written yet.</p>';
  const [head, ...steps] = read(path).split(/^## /m);
  const [, by, intro] = head.match(/^by: (.+)\n([\s\S]*)$/);
  const paras = (t) => t.trim().split(/\n\n+/).map((x) => `<p>${prose(x)}</p>`).join('\n');
  return `<p class="note">Explanation written by ${esc(by)}. It is not checked by Lean, and no human has proof-read it yet.</p>
${paras(intro)}
<ol class="proof">${steps.map((s) => {
    const [title, ...rest] = s.split('\n');
    let body = rest.join('\n');
    const take = (key) => { const m = body.match(new RegExp(`^${key}: (.+)$`, 'm')); if (m) body = body.replace(m[0], ''); return m?.[1]; };
    const names = (take('lean') ?? '').split(', ').filter(Boolean);
    const figure = take('figure');
    for (const n of names) if (!anchors[n]) throw new Error(`${path}: no Lean declaration called ${n}`);
    return `<li><h3>${prose(title)}</h3>${paras(body)}${figure ? FIGURES[figure] : ''}
<p class="links">In Lean: ${names.map((n) => `<a href="#${anchors[n]}"><code>${esc(n)}</code></a>`).join(', ') || 'no lemma for this step'}</p></li>`;
  }).join('\n')}</ol>`;
}

// The Lean files of a checked problem: statement, definitions, main proof, lemmas.
function leanFiles(p, module) {
  const base = 'lean/LeanBoard';
  const main = `${base}/Proofs/${module}.lean`;
  const stmt = `${base}/Statements/${module}.lean`;
  const defs = [...read(stmt).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((m) => `${base}/Defs/${m[1]}.lean`);
  const dir = `${base}/Proofs/${module}`;
  const lemmas = existsSync(join(ROOT, dir)) ? readdirSync(join(ROOT, dir)).sort().map((f) => `${dir}/${f}`) : [];
  return { stmt, defs, main, lemmas };
}

function leanSection(p, module) {
  if (!module) {
    return { html: `<p>The statement has not been brought into this project yet. This is only a pointer to the source.</p>${lean(p.lean)}`, anchors: {} };
  }
  const f = leanFiles(p, module);
  const anchors = {};
  const checked = p.check.level === 'kernel-checked';
  const mark = checked ? '<span class="mark">✓ Checked by the Lean kernel</span>' : '<span class="open">Not accepted yet</span>';
  const block = (path, title, badge, open) => {
    const id = `lean-${path.split('/').pop().replace('.lean', '')}`;
    const src = read(path);
    const decls = [...src.matchAll(/^(?:private )?theorem (?:\w+\.variants\.)?([^\s({[:]+)/gm)].map((m) => m[1]);
    if (badge) for (const d of decls) anchors[d] ??= id;
    return `<details id="${id}"${open ? ' open' : ''}><summary>${esc(title)} ${badge}</summary>${lean(src)}</details>`;
  };
  const name = (path) => {
    const m = read(path).match(/^theorem ([^\s({[:]+)/m);
    return m ? `Lemma ${m[1]}` : path.split('/').pop();
  };
  const html = [
    '<p>The statement ends in <code>sorry</code> on purpose: it only fixes what has to be proved. The proof is in the files below it.</p>',
    block(f.stmt, 'The statement, locked before the proof began', '', true).replace('id="lean-', 'id="statement-'),
    ...f.defs.map((d) => block(d, 'The definitions it uses', '', false).replace('id="lean-', 'id="defs-')),
    block(f.main, f.lemmas.length ? 'The main proof, which joins the lemmas' : 'The proof', mark, !f.lemmas.length),
    ...f.lemmas.map((l) => block(l, name(l), mark, false)),
  ].join('\n');
  const again = `<h3>Check it yourself</h3>
<p>You need Lean’s <code>elan</code>, Lua and <code>jq</code>.</p>
<pre class="plain"><code>git clone ${REPO}
cd lean/lean &amp;&amp; lake exe cache get &amp;&amp; cd ..
lua scripts/check_proofs.lua</code></pre>
<p class="small">Checked with Lean ${esc(p.check.toolchain?.split(':v').pop() ?? '')} and Mathlib <code>${esc(p.check.mathlibRev?.slice(0, 10) ?? '')}</code>. Axioms: ${esc((p.check.axioms ?? []).join(', '))}.</p>`;
  return { html: html + again, anchors };
}

const TIER = { 'claude-opus-5-5': [1, 'Large model'], 'claude-sonnet-5-5': [2, 'Medium model'], 'claude-haiku-5-5': [3, 'Small model'] };
const secs = (s) => (Date.parse(s.end) - Date.parse(s.start)) / 1000;

function metrics(spans, steps) {
  const agents = spans.filter((s) => s.attributes.tokens_total);
  const provers = spans.filter((s) => s.name === 'lean.prove').sort((a, b) => a.attributes.lemma - b.attributes.lemma);
  const plan = spans.find((s) => s.name === 'lean.plan');
  const checks = spans.filter((s) => s.name === 'lean.check');
  const sum = (list, f) => list.reduce((a, s) => a + f(s), 0);
  const tries = sum(provers, (s) => s.attributes.compile_attempts);
  const total = sum(agents, (s) => s.attributes.tokens_total);
  const t0 = Math.min(...spans.map((s) => Date.parse(s.start)));
  const t1 = Math.max(...spans.map((s) => Date.parse(s.end)));
  const tile = (v, l) => `<div><dt>${l}</dt><dd>${v}</dd></div>`;
  const rows = [plan, ...provers, ...checks];
  const label = (s) => s === plan ? (provers.length ? 'Plan' : 'Plan and proof') : s.name === 'lean.check' ? (s === checks[0] ? 'First check' : 'Second check')
    : steps.find((x) => x.lemma === s.attributes.lemma)?.decl ?? `Lemma ${s.attributes.lemma}`;
  const who = (s) => TIER[s.attributes.model] ?? [0, 'Lean, no AI'];
  const tiles = provers.length
    ? [[`${provers.filter((s) => s.attributes.outcome === 'proved').length} of ${provers.length}`, 'lemma jobs that succeeded'], [num(agents.length), 'agents'], [`${secs(plan)} s`, 'planning'],
      [`${(Math.max(...provers.map((s) => Date.parse(s.end))) - Math.min(...provers.map((s) => Date.parse(s.start)))) / 1000} s`, 'proving, side by side'], [num(total), 'tokens used by the agents'], [`${tries - provers.length} of ${tries}`, 'compile attempts that failed']]
    : [[num(plan.attributes.lemmas), 'lemmas proved'], ['1', 'agent'], [`${secs(plan)} s`, 'planning and proving'], [num(total), 'tokens used by the agent']];
  const pos = (t) => (((Date.parse(t) - t0) / (t1 - t0)) * 100).toFixed(2);
  const kinds = [...new Map(rows.map((s) => [who(s)[0], who(s)])).values()];
  return `<dl class="tiles">
${tiles.map(([v, l]) => tile(v, l)).join('')}
</dl>
<h3>When each step ran</h3>
<p class="legend">${kinds.map(([k, l]) => `<span><i class="k${k}"></i>${l}</span>`).join('')}</p>
<div class="chart" role="img" aria-label="Timeline of the steps in this run. The table below has the same data.">
${rows.map((s) => `<div class="row"><span class="name">${esc(label(s))}</span><span class="track"><span class="bar k${who(s)[0]}" tabindex="0" style="left:${pos(s.start)}%;width:${(pos(s.end) - pos(s.start)).toFixed(2)}%"><span class="tip">${esc(label(s))}: ${secs(s)} s${s.attributes.tokens_total ? `, ${num(s.attributes.tokens_total)} tokens` : ''}</span></span></span><span class="val">${secs(s)} s</span></div>`).join('\n')}
<div class="row axis"><span class="name"></span><span class="track"><span>0 s</span><span>${Math.round((t1 - t0) / 1000)} s</span></span><span class="val"></span></div></div>
<details><summary>The same numbers as a table</summary><div class="scroll"><table><thead><tr><th>Step</th><th>Done by</th><th>Seconds</th><th>Tokens</th><th>Compile attempts</th></tr></thead><tbody>
${rows.map((s) => `<tr><td>${esc(label(s))}</td><td>${who(s)[1]}</td><td>${secs(s)}</td><td>${s.attributes.tokens_total ? num(s.attributes.tokens_total) : '–'}</td><td>${s.attributes.compile_attempts ?? '–'}</td></tr>`).join('\n')}
</tbody></table></div></details>`;
}

const blobs = new Map();
function snapshot(commit, files) {
  const list = git('ls-tree', '-r', commit, '--', 'lean/LeanBoard').trim().split('\n')
    .map((l) => l.match(/^\d+ blob (\w+)\t(.+)$/).slice(1)).filter(([, path]) => path.includes(files));
  for (const [sha] of list) if (!blobs.has(sha)) blobs.set(sha, git('cat-file', 'blob', sha));
  const gaps = list.filter(([sha]) => /^\s*sorry$/m.test(blobs.get(sha)) ).filter(([, path]) => path.includes('/Proofs/')).length;
  const short = commit.slice(0, 7);
  return `<details class="snap"><summary>Open the proof as it was here</summary>
<p>${list.some(([, p]) => p.includes('/Proofs/')) ? (gaps ? `${gaps} lemmas still had gaps.` : 'No gaps were left.') : 'There was no proof yet.'}</p>
<ul>${list.map(([sha, path]) => `<li><a href="/blob/${sha}.txt">${esc(path.replace('lean/LeanBoard/', ''))}</a></li>`).join('')}</ul>
<p>To continue from this point:</p>
<pre class="plain"><code>git clone ${REPO} &amp;&amp; cd lean
git switch -c my-attempt ${short}</code></pre>
<p><a href="${REPO}/commit/${commit}">See commit ${short} on GitHub</a></p></details>`;
}

function process(p, anchors) {
  const run = readdirSync(join(ROOT, 'lean/journal')).map((d) => `lean/journal/${d}`)
    .find((d) => existsSync(join(ROOT, d, 'steps.json')) && JSON.parse(read(`${d}/steps.json`)).problem === p.id);
  if (!run) return null;
  const { steps, notes, files } = JSON.parse(read(`${run}/steps.json`));
  const spans = read(`${run}/spans.jsonl`).trim().split('\n').map((l) => JSON.parse(l))
    .sort((a, b) => a.start.localeCompare(b.start));
  const byId = Object.fromEntries(steps.map((s) => [s.id, s]));
  const back = (s) => !s.after ? '<p class="links">This is where the run began.</p>'
    : `<p class="links">What led to this: ${s.after.map((a) => `<a href="#step-${a}">${esc(byId[a].lemma ? byId[a].decl : byId[a].title)}</a>`).join(', ')}</p>`;
  const item = (s) => {
    const span = s.lemma && spans.find((x) => x.attributes.lemma === s.lemma);
    return `<li id="step-${s.id}"><h3>${esc(s.title)}</h3>
<p class="small">${esc(s.kind)} · ${s.at.slice(11, 16)} UTC · ${esc(s.who)}${span ? ` · ${secs(span)} s · ${num(span.attributes.tokens_total)} tokens` : ''}</p>
<p>${esc(s.text)}</p>
${s.decl ? `<p class="links">In Lean: <a href="#${anchors[s.decl]}"><code>${esc(s.decl)}</code></a></p>` : ''}
${s.dropped ? `<details class="dead"><summary>${s.dropped.length} ideas it dropped</summary><ul>${s.dropped.map(([a, b]) => `<li><strong>${esc(a)}.</strong> ${esc(b)}</li>`).join('')}</ul><p>${esc(s.droppedNote)}</p></details>` : ''}
${s.commit ? snapshot(s.commit, files) : ''}${back(s)}</li>`;
  };
  return `${metrics(spans, steps)}
<h3>What these numbers do not show</h3><ul>${notes.map((n) => `<li>${esc(n)}</li>`).join('')}</ul>
<h2 id="backwards">Backwards, from the result to the start</h2>
<p>The latest step comes first. Follow “What led to this” to go back one step.</p>
<ol class="steps" reversed>${[...steps].reverse().map(item).join('\n')}</ol>
<p class="small">Raw data: <a href="${REPO}/tree/main/${run}">the journal, with its trace</a>.</p>`;
}

const shell = (title, description, body) => `<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title><meta name="description" content="${esc(description)}">
<meta name="color-scheme" content="light dark"><link rel="icon" type="image/png" href="/favicon.png"><link rel="stylesheet" href="/site.css"></head>
<body>${body}</body></html>
`;

function page(p, module) {
  const t = trust(p);
  const code = leanSection(p, module);
  const story = process(p, code.anchors);
  const nav = [['result', 'Result'], ['proof', 'Proof'], ['lean', 'Lean'], ...(story ? [['process', 'How it happened'], ['backwards', 'Backwards']] : [])];
  return shell(`${p.title} · Lean progress board`, `${p.plain} ${t.map((x) => x.text).join(' ')}`, `
<header><a href="/problems/">All problems</a><h1>${esc(p.title)}</h1></header>
<main>
<section aria-label="The problem"><p class="lead">${esc(p.plain)}</p>
<div class="formula">${math(p.latex, true)}</div>
<details><summary>LaTeX source</summary><pre class="plain"><code>${esc(p.latex)}</code></pre></details>
<p class="small">Source: ${p.sourceUrl ? `<a href="${esc(p.sourceUrl)}">${esc(p.source)}</a>` : esc(p.source)}${p.licence ? ` (${esc(p.licence)})` : ''}</p></section>
<nav aria-label="On this page">${nav.map(([h, l]) => `<a href="#${h}">${l}</a>`).join('')}</nav>
<section id="result"><h2>The result, and how far to trust it</h2><ul class="trust">
${t.map((x) => `<li class="${x.ok === true ? 'yes' : x.ok === false ? 'no' : 'info'}"><strong>${esc(x.text)}</strong>${x.more ? ` ${esc(x.more)}` : ''}</li>`).join('\n')}</ul></section>
<section id="proof"><h2>The proof, explained</h2>${explanation(p.id, code.anchors)}</section>
<section id="lean"><h2>The Lean code</h2>${code.html}</section>
${story ? `<section id="process"><h2>How it happened</h2>${story}</section>` : ''}
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`);
}

function index(problems) {
  return shell('All problems · Lean progress board', 'Every problem on the Lean progress board, with what has been checked here.', `
<header><a href="/">Board</a><h1>All problems</h1></header><main><p class="lead">Each page shows the problem, how far to trust the result, the Lean code and, where we have it, how the proof came about.</p>
<ul class="problems">${problems.map((p) => `<li><a href="/p/${p.id}/">${esc(p.title)}</a><p>${esc(p.plain)}</p><p class="small">${esc(trust(p).slice(1).map((x) => x.text).join(' '))}</p></li>`).join('\n')}</ul></main>`);
}

async function main() {
  shiki = await createHighlighter(LEAN);
  const { problems } = JSON.parse(read('assets/problems.json'));
  const modules = Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module]));
  const out = new Map();
  for (const p of problems) {
    if (!p.plain || !p.known) throw new Error(`${p.id}: needs "plain" and "known"`);
    out.set(`web/p/${p.id}/index.html`, page(p, modules[p.id]));
  }
  out.set('web/problems/index.html', index(problems));
  for (const [sha, text] of blobs) out.set(`web/blob/${sha}.txt`, text);
  // Every link to a place on the same page must lead somewhere.
  for (const [path, html] of out) {
    if (!path.endsWith('.html')) continue;
    const ids = new Set([...html.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]));
    for (const [, a] of html.matchAll(/href="#([^"]+)"/g)) if (!ids.has(a)) throw new Error(`${path}: nothing at #${a}`);
  }
  if (globalThis.process.argv.includes('--check')) {
    const old = [...out].filter(([p, s]) => !existsSync(join(ROOT, p)) || read(p) !== s).map(([p]) => p);
    if (old.length) { console.error(`out of date: ${old.join(', ')}\nrun: node scripts/build-pages.mjs`); globalThis.process.exit(1); }
    console.log(`ok: ${out.size} files are up to date`);
    return;
  }
  for (const d of ['web/p', 'web/problems', 'web/blob']) rmSync(join(ROOT, d), { recursive: true, force: true });
  for (const [p, s] of out) { mkdirSync(dirname(join(ROOT, p)), { recursive: true }); writeFileSync(join(ROOT, p), s); }
  console.log(`wrote ${out.size} files`);
}

if (globalThis.process.argv[1] === fileURLToPath(import.meta.url)) await main();
