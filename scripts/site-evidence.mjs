// The evidence on a theorem page: the box that says how far to trust it, and the record of how it was made.
//
//   node scripts/site-evidence.mjs           read the dates from git into lean/journal/evidence/history.json
//   node scripts/site-evidence.mjs --check   fail if that file is out of date
//
// The dates are stored, because the deploy build may lack the git history. The other files are written by hand:
//   lean/journal/evidence/records.json   what was measured or kept for each theorem, and what was not
//   lean/journal/evidence/repeats.json   the blind repeats, and how each differs from our proof
//   lean/journal/blind/*.lean            those proofs, as the agents left them
//   lean/journal/<run>/                  a run told step by step (build-pages.mjs shows it)
//
// A page never fills a gap: where nothing was kept it says so.
import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { ROOT, REPO, read, esc, day, origin, proofFiles } from './site-lib.mjs';
import { ASKED, exampleRow } from './human-examples.mjs';

const DIR = 'lean/journal/evidence';
const json = (f) => (existsSync(join(ROOT, DIR, f)) ? JSON.parse(read(`${DIR}/${f}`)) : {});

// ---- places for others ---------------------------------------------------------------------------
// Two pieces that other modules may give. A page is whole without them. To switch one on, create the module with
// the function, and rebuild. Each takes a problem and returns HTML, or '' for nothing.
//   scripts/site-graph.mjs    export function localGraph(p)          a small graph, above the proof
//   scripts/site-review.mjs   export function reviewBadge(problemId) the badge, in the line "Nobody has checked …"
const optional = async (file, name) => (existsSync(join(ROOT, 'scripts', file)) ? (await import(`./${file}`))[name] ?? null : null);
export const hooks = { localGraph: null, reviewBadge: null };
export async function loadHooks() {
  hooks.localGraph ??= await optional('site-graph.mjs', 'localGraph');
  hooks.reviewBadge ??= await optional('site-review.mjs', 'reviewBadge');
}
export const graphSlot = (p) => hooks.localGraph?.(p) || '';
const reviewSlot = (p) => {
  const badge = hooks.reviewBadge?.(p.id);
  return badge ? ` <span class="review">${/<a /.test(badge) ? badge : `<a href="/human-needed/${p.id}/">${badge}</a>`}</span>` : '';
};

// ---- dates from git --------------------------------------------------------------------------------
const git = (...a) => execFileSync('git', ['-C', ROOT, ...a], { encoding: 'utf8', maxBuffer: 1 << 28 });
const commits = (path) => git('log', '--reverse', '--topo-order', '--format=%H %cI', '--', path).trim().split('\n').filter(Boolean).map((l) => {
  const [id, at] = l.split(' ');
  return { id, at: new Date(at).toISOString().replace('.000', '') };
});
const show = (id, path) => { try { return execFileSync('git', ['-C', ROOT, 'show', `${id}:${path}`], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }); } catch { return null; } };
const gapsIn = (src) => (src.match(/^\s*(?:.*:= (?:by )?)?sorry\s*$/gm) ?? []).length;
// The first commit from which `good` holds until today.
function since(list, good) {
  let from = null;
  for (const c of list) from = good(c) ? from ?? c : null;
  return from;
}

export function history() {
  const { problems } = JSON.parse(read('lean/problems.json'));
  const lock = commits('lean/statements.lock').map((c) => ({ ...c, text: show(c.id, 'lean/statements.lock') ?? '' }));
  const now = read('lean/statements.lock');
  const reports = commits('lean/check-report.json').map((c) => ({ ...c, report: JSON.parse(show(c.id, 'lean/check-report.json') ?? '{"results":{}}') }));
  const out = {};
  for (const p of problems.filter((x) => x.module)) {
    const base = 'lean/LeanBoard';
    const stmt = `${base}/Statements/${p.module}.lean`;
    const text = read(stmt);
    const line = now.split('\n').find((l) => l.endsWith(`Statements/${p.module}.lean`));
    const statement = since(commits(stmt), (c) => show(c.id, stmt) === text);
    const locked = line && since(lock, (c) => c.text.includes(line));
    const files = git('ls-files', '--', ...proofFiles(p.module)).trim().split('\n').filter(Boolean);
    const first = commits(`${base}/Proofs/${p.module}.lean`)[0];
    const parts = files.map((f) => {
      const c = since(commits(f), (x) => { const s = show(x.id, f); return s !== null && gapsIn(s) === 0; });
      return c && { file: f.replace(`${base}/`, '').replace('Proofs/', ''), commit: c.id, at: c.at };
    });
    const levels = [];
    for (const r of reports) {
      const level = r.report.results[p.id]?.level;
      if (!level || levels.at(-1)?.level === level) continue;
      levels.push({ level, commit: r.id, at: r.at, checkedAt: r.report.checkedAt });
    }
    out[p.id] = { statement: statement && { commit: statement.id, at: statement.at }, locked: locked ? { commit: locked.id, at: locked.at } : null,
      first: first && { commit: first.id, at: first.at }, parts, levels };
  }
  return out;
}

// ---- pieces of a page -------------------------------------------------------------------------------
const clock = (iso) => `${day(iso)}, ${iso.slice(11, 16)} UTC`;
const commit = (id) => `<a href="${REPO}/commit/${id}">${id.slice(0, 7)}</a>`;
const LEVEL = {
  'has-sorry': 'Lean ran, but the proof still had gaps',
  unfinished: 'No gaps were left, but the full check did not finish',
  stale: 'The check was out of date',
  'extra-axioms': 'Lean refused it: it used an axiom that we do not allow',
  rejected: 'Lean refused it',
};
// Where a careful reader should look first: the people who wrote it or keep the record, then code, then the rest.
const CODE = [2, 3]; // these two hold Lean code; every other place tells the mathematics
const RANK = [
  /(^|\.)(doi|arxiv|ams|claymath|eudml|numdam|jstor|projecteuclid|encyclopediaofmath|wikipedia|archive|springer|cambridge)\.\w+$/, /(erdosproblems\.com|palomar-registry\.org)$/, /leanprover-community\.github\.io$/, /github\.com$/];
const rank = (l) => { const r = RANK.findIndex((x) => x.test(new URL(l.url).host)); return r < 0 ? RANK.length : r; };
export const bestLinks = (links) => links.filter((l) => l.url).map((l, i) => [rank(l), i, l]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(([, , l]) => l);

const names = (list) => list.length < 2 ? list.join('') : `${list.slice(0, -1).join(', ')} and ${list.at(-1)}`;

// `tr` are the fixed sentences of trust() in build-pages.mjs: nothing here may say more than they do.
export function trustBox(p, module, tr) {
  const [known, checked, read1] = tr;
  const e = p.elsewhere;
  const row = (cls, mark, head, body) => `<li class="${cls}"><h3>${mark}${head}</h3>\n${body}</li>`;
  const line = (x) => `<p><strong>${esc(x.text)}</strong>${x.more ? ` ${esc(x.more)}` : ''}</p>`;
  const cls = (x) => (x.ok === true ? 'yes' : x.ok === false ? 'no' : 'info');
  const links = bestLinks(e.links), told = links.filter((l) => !CODE.includes(rank(l))).slice(0, 3);
  const list = (x) => x.map((l) => `<a href="${esc(l.url)}">${esc(l.label)}</a>`).join('; ');
  const out = [row('info', origin('known'), ' What is known', `${line(known)}
<p>${told.length ? `Check it at: ${list(told)}.` : `We have not linked a paper or a page that states it yet.${links.length ? ` Related code: ${list(links.slice(0, 2))}.` : ''}`} <a href="#elsewhere">All references</a>.</p>`)];
  if (e.made) out.push(row('info', origin('here'), ' What was made here', `<p>${esc(e.made)}</p>
<p>Other Lean proofs: ${esc(e.text)}${e.searched ? ` <span class="small">Searched on ${day(e.searched)}.</span>` : ''} <a href="#evidence">How it was made</a>.</p>`));
  const lock = module && Object.fromEntries(read('lean/statements.lock').trim().split('\n').map((l) => l.split('  ').reverse()));
  const mine = module ? [`LeanBoard/Statements/${module}.lean`, ...[...read(`lean/LeanBoard/Statements/${module}.lean`).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((m) => `LeanBoard/Defs/${m[1]}.lean`)].filter((f) => lock[f]) : [];
  const facts = p.check ? `<dl class="facts">
${mine.map((f) => `<div><dt>Fingerprint of ${f.includes('/Defs/') ? `the definitions in ${esc(f.split('/').pop())}` : 'the statement'} (SHA-256)</dt><dd><code>${lock[f]}</code></dd></div>`).join('\n')}
<div><dt>Axioms used</dt><dd>${esc(names(p.check.axioms ?? []))}</dd></div>
${p.check.level === 'kernel-checked' ? `<div><dt>Replayed in the kernel by leanchecker</dt><dd>${clock(p.check.checkedAt)}</dd></div>` : ''}
<div><dt>Versions</dt><dd>Lean ${esc(p.check.toolchain?.split(':v').pop() ?? '')}, Mathlib <code>${esc(p.check.mathlibRev?.slice(0, 10) ?? '')}</code></dd></div></dl>
<p class="small">The kernel is the small core of Lean that accepts or refuses every step. The fingerprint changes if one letter of the file changes. <a href="#check-it">Check it yourself</a>.</p>` : '';
  if (checked) out.push(row(cls(checked), '', 'What Lean checked', line(checked) + facts));
  const like = module && exampleRow(p.id);
  if (like) out.push(row('info', '', ASKED, like));
  if (read1) out.push(row(cls(read1), '', p.review ? 'What a person checked' : 'What nobody has checked',
    `${line(read1)}
<p>Read <a href="#statement">the statement</a>, or <a href="${REPO}/blob/main/lean/LeanBoard/Statements/${module}.lean">its file on GitHub</a>.${reviewSlot(p)}</p>`));
  return `<ul class="trust box">\n${out.join('\n')}</ul>`;
}

function dates(h) {
  if (!h?.statement) return '<p>The dates of this theorem have not been collected yet.</p>';
  const rows = [];
  const add = (at, what, id) => rows.push([at, what, id]);
  const together = h.first && h.statement.commit === h.first.commit;
  const groups = new Map();
  for (const x of h.parts.filter(Boolean)) groups.set(x.commit, [...(groups.get(x.commit) ?? []), x]);
  const whole = groups.size === 1;
  const withProof = groups.has(h.statement.commit);
  const lockedNow = h.locked?.commit === h.statement.commit;
  add(h.statement.at, `The statement, as it is today${lockedNow ? ', with its fingerprint' : ''}${withProof && whole ? ', and the whole proof' : ''}`, h.statement.commit);
  if (h.locked && !lockedNow) add(h.locked.at, 'The fingerprint of the statement was recorded', h.locked.commit);
  for (const [id, list] of groups) {
    if (whole && id === h.statement.commit) continue;
    const files = list.map((x) => (x.file.includes('/') ? `<code>${esc(x.file.split('/').pop().replace('.lean', ''))}</code>` : 'the main proof')).join(', ');
    add(list[0].at, whole ? 'The proof, without gaps' : `No gaps of its own left in ${files}`, id);
  }
  for (const l of h.levels) {
    add(l.checkedAt, l.level === 'kernel-checked' ? '<strong>The full check passed, with the kernel replay</strong>' : `${LEVEL[l.level] ?? esc(l.level)}`, l.commit);
    if (l.level === 'kernel-checked') break;
  }
  rows.sort((a, b) => Date.parse(a[0]) - Date.parse(b[0]));
  const later = h.first && Date.parse(h.statement.at) < Math.max(...h.parts.filter(Boolean).map((x) => Date.parse(x.at)));
  const order = withProof && whole
    ? 'The statement and the whole proof arrive in the same commit. So the history cannot show that the statement was fixed before the proof.'
    : later && !withProof ? 'The statement is older than the proof in the history.' : later ? 'The statement arrives with a first part of the proof, and the rest is later.' : together ? 'The statement and the first version of the proof arrive in the same commit.' : '';
  const pass = h.levels.find((l) => l.level === 'kernel-checked');
  const early = pass && h.parts.filter(Boolean).some((x) => Date.parse(x.at) > Date.parse(pass.checkedAt));
  return `<div class="scroll"><table class="dates"><thead><tr><th>When</th><th>What the record shows</th><th>Commit</th></tr></thead><tbody>
${rows.map(([at, what, id]) => `<tr><td>${clock(at)}</td><td>${what}</td><td>${commit(id)}</td></tr>`).join('\n')}
</tbody></table></div>
<p>${order}${early ? ' The check ran on the files just before they were committed, so its time is the earlier one.' : ''} The times of the commits come from our own computers. The date of the check is in the report of the checking program.</p>`;
}

function repeat(id, r, blob) {
  if (!r) return '';
  const { runs, ours, summary } = r;
  return `<h3 id="repeats">Proved again, blind ${origin('measured')}</h3>
<p>On 23 December 2026 ${runs.length === 2 ? 'two' : 'three'} AI agents each proved this theorem again. They saw only the Lean statement and Mathlib, and were told not to look at our proof. A program searched their transcripts and found no use of our files. ${runs.length === 2 ? 'Both' : 'All three'} proofs hold: the same statement, no gaps, only the three standard axioms.</p>
<div class="scroll"><table><thead><tr><th>Run</th><th>Seconds</th><th>Checks</th><th>Refused</th><th>Lines</th></tr></thead><tbody>
<tr><td>Ours</td><td>${ours.seconds ?? 'not measured this way'}</td><td>${ours.checks}</td><td>${ours.refused}</td><td>${ours.lines}</td></tr>
${runs.map((x) => `<tr><td><a href="${blob(`lean/journal/blind/${x.file}`)}">${esc(x.name)}</a></td><td>${x.seconds}</td><td>${x.checks}</td><td>${x.refused}</td><td>${x.lines}</td></tr>`).join('\n')}
</tbody></table></div>
<p class="small">Checks: how often Lean read a draft. Refused: how many of them it did not accept.</p>
<h4>The way each proof takes</h4><ul>
<li><strong>Ours.</strong> ${esc(ours.way)}</li>
${runs.map((x) => `<li><strong>${esc(x.name)}: ${x.different ? 'another way' : 'the same way'}.</strong> ${esc(x.way)}</li>`).join('\n')}</ul>
<p>${esc(summary)}</p>
<h4>What this does not show</h4><ul>
<li><strong>Nothing about the statement.</strong> Every agent was given the same Lean statement. If it does not say what you mean, all these proofs prove the wrong thing.</li>
<li><strong>Nothing about new mathematics.</strong> The theorem is in textbooks, and the model may know proofs of it from there. Two runs of one model are not two independent mathematicians.</li>
<li><strong>Little about speed.</strong> Each run was done once. In four pairs of runs that differed only in a tool nobody used, the times differed by 5 to 17 %. That is too few to say how large chance differences can be. The agents did not all have the same tools: ${esc(r.tools)}</li>
<li><strong>One check less than ours.</strong> Lean’s kernel accepted these proofs when they were compiled, but we did not replay them with leanchecker.</li></ul>`;
}

// `story` is true when a run of this theorem is told step by step below; `blob(path)` gives the address of a file as text.
export function evidence(p, { story, blob }) {
  const h = json('history.json')[p.id];
  const rec = json('records.json')[p.id];
  const kept = rec?.kept ?? [];
  const missing = [...(rec?.missing ?? []), ...(story ? [] : ['A journal of the attempts: what was tried, what Lean refused, and what was changed.'])];
  return `<section id="evidence"><h2>How we got here: the evidence</h2>
<h3 id="dates">Dates on record</h3>
${dates(h)}
<h3 id="records">What else was kept</h3>
${kept.length ? `<ul>${kept.map((k) => `<li>${k.origin ? `${origin(k.origin)} ` : ''}${esc(k.text)}${k.from ? ` <span class="small">From <a href="${REPO}/blob/main/${esc(k.from)}">${esc(k.from)}</a>.</span>` : ''}</li>`).join('\n')}</ul>` : ''}
${story ? '<p>The run is told step by step <a href="#process">below</a>.</p>' : ''}
${missing.length ? `<p><strong>No record was kept of:</strong></p><ul>${missing.map((m) => `<li>${esc(m)}</li>`).join('\n')}</ul><p class="small">We do not reconstruct what was not recorded.</p>` : ''}
${repeat(p.id, json('repeats.json')[p.id], blob)}</section>`;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const path = join(ROOT, DIR, 'history.json');
  if (git('rev-parse', '--is-shallow-repository').trim() === 'true') { console.error('this clone has no full history: git fetch --unshallow'); process.exit(1); }
  const text = `${JSON.stringify(history(), null, 1)}\n`;
  if (process.argv.includes('--check')) {
    if (!existsSync(path) || readFileSync(path, 'utf8') !== text) { console.error('out of date: run node scripts/site-evidence.mjs'); process.exit(1); }
    console.log('ok: the dates are up to date');
  } else { writeFileSync(path, text); console.log(`wrote ${dirname(path)}/history.json`.replace(`${ROOT}/`, '')); }
}
