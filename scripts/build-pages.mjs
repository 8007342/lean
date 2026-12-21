// Writes the static site into site/, which scripts/build-web.sh serves at "/".
//
//   node scripts/build-pages.mjs           write the pages
//   node scripts/build-pages.mjs --check   fail if the committed pages are out of date
//
// The output is committed, because the deploy build has no Lean and may lack the git history that
// the snapshots come from. Node, not Lua: the maths (Temml) and Lean colouring (Shiki) need it.
import { scene } from './characters.mjs';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHighlighter } from 'shiki';
import temml from 'temml';
import { ROOT, REPO, FORMAL, read, esc, day, shell, set, status, accentStyle, motif, themes, programme } from './site-lib.mjs';
import { landing, centilean, millennium, fallback, notFound } from './site-pages.mjs';
import { progressData, progress } from './site-progress.mjs';

const git = (...a) => execFileSync('git', ['-C', ROOT, ...a], { encoding: 'utf8' });
const math = (tex, displayMode = false) => temml.renderToString(tex, { displayMode, throwOnError: true });
const num = (n) => n.toLocaleString('en-US');

// What a page says about trust. Fixed sentences, so that no page can claim too much.
export function trust(p) {
  const out = [];
  const level = p.check?.level;
  out.push({ ok: null, text: 'Known result. It was not first proved here.', more: p.known });
  if (level === 'kernel-checked') {
    out.push({ ok: true, text: `The Lean kernel accepted a proof here on ${day(p.check.checkedAt)}.`, more: 'It proves the Lean statement below, using only Lean’s three standard axioms.' });
  } else if (level === 'unfinished') {
    out.push({ ok: false, text: 'Not counted as proved here yet: the full check has not finished.', more: 'No gaps are left, the statement matches the locked one, and only the three standard axioms are used. But the last step, a replay of the whole proof in the Lean kernel, was stopped before it finished, for lack of memory.' });
  } else if (level === 'stale') {
    out.push({ ok: false, text: 'Not counted as proved here: its files changed since the last check.' });
  } else if (level) {
    out.push({ ok: false, text: 'Not proved here.', more: level === 'has-sorry' ? 'The proof still has gaps.' : `The check did not accept it: ${p.check.reason}.` });
  } else if (p.module) {
    out.push({ ok: false, text: 'In progress. Not proved here.', more: 'The statement is in Lean here, and the proof is not finished.' });
  } else {
    out.push({ ok: false, text: 'Not proved here.', more: 'Nobody has started on it here yet.' });
  }
  if (level || p.module) {
    out.push(p.review
      ? { ok: true, text: `A human proof-read the Lean statement on ${day(p.review.date)}.` }
      : { ok: false, text: 'No human has proof-read this yet.', more: 'Lean checks the proof, not whether the Lean statement says what the problem means. Only a person can confirm that.' });
  }
  return out;
}

// Folders that this script owns inside site/. Everything else there is written by hand.
export const GENERATED = ['site/p', 'site/problems', 'site/blob', 'site/millennium', 'site/centilean', 'site/progress', 'site/index.html', 'site/404.html'];
const LEAN = { langs: ['lean4'], themes: ['github-light', 'github-dark'] };
let shiki;
const lean = (code) => shiki.codeToHtml(code.trimEnd(), { lang: 'lean4', themes: { light: 'github-light', dark: 'github-dark' }, defaultColor: false })
  .replace('<pre ', '<pre role="region" aria-label="Lean code" ');

function prose(text) {
  return text.split(/(\$\$[\s\S]+?\$\$|\$[^$]+\$)/).map((t) =>
    t.startsWith('$$') ? math(t.slice(2, -2), true) : t.startsWith('$') ? math(t.slice(1, -1)) : esc(t).replace(/`([^`]+)`/g, '<code>$1</code>')).join('');
}

// How a result here relates to work elsewhere. Written by hand in lean/problems.json ("elsewhere").
function elsewhere(p) {
  const e = p.elsewhere;
  return `<section id="elsewhere"><h2>Made here, and what exists elsewhere</h2>
<p><span class="chip f-${e.formal}">${esc(FORMAL[e.formal])}</span></p>
${e.made ? `<p><strong>Made here.</strong> ${esc(e.made)}</p>` : ''}
<p><strong>Elsewhere.</strong> ${esc(e.text)}</p>
<h3>References</h3><ul class="refs">${e.links.map((l) => `<li>${l.url ? `<a href="${esc(l.url)}">${esc(l.label)}</a>` : `<strong>${esc(l.label)}</strong>`}. ${esc(l.note)}</li>`).join('\n')}</ul></section>`;
}

const FIGURES = {
  zones: `<figure><svg viewBox="0 0 320 150" role="img" aria-label="A number line cut into three zones. From p to p prime each term is at most 1 over p. From p prime to C times p each term is at most 1 over p times p prime. Beyond C times p the terms fall like 1 over m squared.">
<rect class="s1" x="30" y="30" width="80" height="80"/><rect class="s2" x="110" y="82" width="90" height="28"/><path class="s3" d="M200 90 C225 101 255 106 300 107 L300 110 L200 110 Z"/>
<g class="arrow"><path d="M12 110 L308 110"/><path d="M30 104 V116"/><path d="M110 104 V116"/><path d="M200 104 V116"/></g>
<text x="30" y="132" text-anchor="middle">p</text><text x="110" y="132" text-anchor="middle">p′</text><text x="200" y="132" text-anchor="middle">Cp</text>
<text x="70" y="22" text-anchor="middle">each ≤ 1/p</text><text x="155" y="72" text-anchor="middle">≤ 1/(pp′)</text><text x="252" y="80" text-anchor="middle">like 1/m²</text></svg>
<figcaption>How large one term of the tail can be, zone by zone (not to scale). The first zone is the dangerous one, so we choose a prime p with few smooth numbers there.</figcaption></figure>`,
  swaps: `<figure><svg viewBox="0 0 320 190" role="img" aria-label="Four points on the left and four on the right. Each left point is joined to exactly one right point, twice: by solid lines for one colour and by dashed lines for another. No left point has the same partner in both.">
<g class="arrow"><path d="M90 30 L230 30"/><path d="M90 72 L230 72"/><path d="M90 114 L230 114"/><path d="M90 156 L230 156"/></g>
<g class="arrow dashed"><path d="M90 30 L230 72"/><path d="M90 72 L230 30"/><path d="M90 114 L230 156"/><path d="M90 156 L230 114"/></g>
<g class="dot">${[30, 72, 114, 156].map((y) => `<circle cx="90" cy="${y}" r="6"/><circle cx="230" cy="${y}" r="6"/>`).join('')}</g>
<text x="90" y="184" text-anchor="middle">left half</text><text x="230" y="184" text-anchor="middle">right half</text></svg>
<figcaption>Two colours for k = 4, as two ways to pair left with right. Following a solid line and then a dashed one back swaps the left points in two pairs: an even permutation with no fixed point.</figcaption></figure>`,
  arrows: scene('arrows'),
  primes: scene('primes'),
  sectors: `<figure><svg viewBox="0 0 320 186" role="img" aria-label="A half circle of radius 1 above the point p, cut into three slices of 60 degrees, with one arrow in each slice.">
<path class="s1" d="M160 160 L280 160 A120 120 0 0 0 220 56.1 Z"/><path class="s2" d="M160 160 L220 56.1 A120 120 0 0 0 100 56.1 Z"/><path class="s3" d="M160 160 L100 56.1 A120 120 0 0 0 40 160 Z"/>
<g class="arrow"><path d="M160 160 L264 100"/><path d="M160 160 L170.5 40.5"/><path d="M160 160 L56 100"/></g>
<g class="dot"><circle cx="160" cy="160" r="5"/><circle cx="264" cy="100" r="5"/><circle cx="170.5" cy="40.5" r="5"/><circle cx="56" cy="100" r="5"/></g>
<text x="160" y="180" text-anchor="middle">p</text><text x="290" y="164">0°</text><text x="224" y="50">60°</text><text x="96" y="50" text-anchor="end">120°</text><text x="30" y="164" text-anchor="end">180°</text></svg>
<figcaption>At most one arrow fits in each slice.</figcaption></figure>`,
};

function explanation(id, anchors) {
  const path = `lean/explain/${id}.md`;
  if (!existsSync(join(ROOT, path))) return `${scene('building')}<p>No explanation has been written yet.</p>`;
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
  const checked = p.check?.level === 'kernel-checked';
  const pending = p.check?.level === 'unfinished';
  const mark = pending ? '<span class="open">Full check pending</span>' : checked ? '<span class="mark">✓ Checked by the Lean kernel</span>' : '<span class="open">Not accepted yet</span>';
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
  const again = p.check ? `<h3>Check it yourself</h3>
<p>You need Lean’s <code>elan</code>, Lua and <code>jq</code>.</p>
<pre class="plain"><code>git clone ${REPO}
cd lean/lean &amp;&amp; lake exe cache get &amp;&amp; cd ..
lua scripts/check_proofs.lua</code></pre>
<p class="small">Checked with Lean ${esc(p.check.toolchain?.split(':v').pop() ?? '')} and Mathlib <code>${esc(p.check.mathlibRev?.slice(0, 10) ?? '')}</code>. Axioms: ${esc((p.check.axioms ?? []).join(', '))}.</p>`
    : `<h3>Build it yourself</h3>
<p>The proof is not finished, so there is nothing to check yet. You can build what exists. You need Lean’s <code>elan</code>.</p>
<pre class="plain"><code>git clone ${REPO}
cd lean/lean &amp;&amp; lake exe cache get &amp;&amp; lake build</code></pre>
<p class="small">Lemmas that still end in <code>sorry</code> are the gaps.</p>`;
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
${scene('tracks')}
<p>The latest step comes first. Follow “What led to this” to go back one step.</p>
<ol class="steps" reversed>${[...steps].reverse().map(item).join('\n')}</ol>
<p class="small">Raw data: <a href="${REPO}/tree/main/${run}">the journal, with its trace</a>.</p>`;
}

function page(p, module, t) {
  const tr = trust({ ...p, module });
  const code = leanSection(p, module);
  const story = process(p, code.anchors);
  const st = status({ ...p, module });
  const nav = [['result', 'Result'], ['elsewhere', 'Here and elsewhere'], ['proof', 'Proof'], ['lean', 'Lean'], ...(story ? [['process', 'How it happened'], ['backwards', 'Backwards']] : [])];
  const group = themes().groups.find((g) => g.id === t.group);
  return shell({
    title: `${p.title} · Lean progress board`,
    description: `${p.plain} ${tr.map((x) => x.text).join(' ')}`,
    current: `/p/${p.id}/`, themed: true, style: accentStyle(t),
    body: `
<main id="main">
<div class="hero"><div class="motif" data-motif="${esc(t.motif)}">${motif(t)}</div><div>
<p class="kicker">${esc(group.title)} · <span class="chip s-${st.id}">${esc(st.label)}</span></p>
<h1>${esc(p.title)}</h1></div></div>
<section aria-label="The problem"><p class="lead">${esc(p.plain)}</p>
<div class="formula">${math(p.latex, true)}</div>
<details><summary>LaTeX source</summary><pre class="plain"><code>${esc(p.latex)}</code></pre></details>
<p class="small">Source: ${p.sourceUrl ? `<a href="${esc(p.sourceUrl)}">${esc(p.source)}</a>` : esc(p.source)}${p.licence ? ` (${esc(p.licence)})` : ''}</p></section>
<nav class="onpage" aria-label="On this page">${nav.map(([h, l]) => `<a href="#${h}">${l}</a>`).join('')}</nav>
<section id="result"><h2>The result, and how far to trust it</h2><ul class="trust">
${tr.map((x) => `<li class="${x.ok === true ? 'yes' : x.ok === false ? 'no' : 'info'}"><strong>${esc(x.text)}</strong>${x.more ? ` ${esc(x.more)}` : ''}</li>`).join('\n')}</ul></section>
${elsewhere(p)}
<section id="proof"><h2>The proof, explained</h2>${explanation(p.id, code.anchors)}</section>
<section id="lean"><h2>The Lean code</h2>${code.html}</section>
${story ? `<section id="process"><h2>How it happened</h2>${story}</section>` : ''}
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`,
  });
}

async function main() {
  shiki = await createHighlighter(LEAN);
  const { problems } = JSON.parse(read('assets/problems.json'));
  const modules = Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module]));
  const th = themes();
  const prog = programme();
  set({ problems, themes: th, programme: prog });
  const out = new Map();
  for (const p of problems) {
    if (!p.plain || !p.known || !FORMAL[p.elsewhere?.formal]) throw new Error(`${p.id}: needs "plain", "known" and "elsewhere"`);
    const t = th.problems[p.id];
    if (!t) throw new Error(`${p.id}: add it to lean/themes.json (group, motif, accent, accentDark, card, caption)`);
    out.set(`site/p/${p.id}/index.html`, page(p, modules[p.id], t));
  }
  for (const p of prog.problems) out.set(`site/millennium/${p.id}/index.html`, millennium(p, th.problems[p.id], prog));
  out.set('site/index.html', landing(problems.map((p) => ({ ...p, module: modules[p.id] })), th, prog));
  out.set('site/centilean/index.html', centilean());
  out.set('site/progress/index.html', progress(progressData(problems, modules), shell));
  out.set('site/problems/index.html', fallback());
  out.set('site/404.html', notFound());
  for (const [sha, text] of blobs) out.set(`site/blob/${sha}.txt`, text);
  // Every link to a place on the same page must lead somewhere.
  for (const [path, html] of out) {
    if (!path.endsWith('.html')) continue;
    const ids = new Set([...html.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]));
    for (const [, a] of html.matchAll(/href="#([^"]+)"/g)) if (!ids.has(a)) throw new Error(`${path}: nothing at #${a}`);
    // A link to another page of this site must lead to a page that exists. /board/ is built apart.
    for (const [, a] of html.matchAll(/href="(\/[^"#]*)/g)) {
      const known = a === '/board/' || out.has(`site${a}index.html`) || out.has(`site${a}`) || existsSync(join(ROOT, 'site', a));
      if (!known) throw new Error(`${path}: nothing at ${a}`);
    }
  }
  if (globalThis.process.argv.includes('--check')) {
    const old = [...out].filter(([p, s]) => !existsSync(join(ROOT, p)) || read(p) !== s).map(([p]) => p);
    if (old.length) { console.error(`out of date: ${old.join(', ')}\nrun: node scripts/build-pages.mjs`); globalThis.process.exit(1); }
    console.log(`ok: ${out.size} files are up to date`);
    return;
  }
  for (const d of GENERATED) rmSync(join(ROOT, d), { recursive: true, force: true });
  for (const [p, s] of out) { mkdirSync(dirname(join(ROOT, p)), { recursive: true }); writeFileSync(join(ROOT, p), s); }
  console.log(`wrote ${out.size} files`);
}

if (globalThis.process.argv[1] === fileURLToPath(import.meta.url)) await main();
