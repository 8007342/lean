// The progress page (/progress/): what is finished, who did it, what the attempts cost, and what is slow today.
// Every number is read from the repository at build time: the lemma files and their git history,
// lean/journal/swarm-1/attempts.jsonl, lean/journal/local-models-1 and lean/journal/local-models-laptop.
// Nothing here may call a whole problem proved: that comes only from the check (status() in site-lib.mjs).
import { execFileSync } from 'node:child_process';
import { existsSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT, REPO, FORMAL, read, esc, status, accentStyle, origin } from './site-lib.mjs';
import { declarations } from './proof-page.mjs';
import { day as fullDay } from './site-findings.mjs';

const git = (...a) => execFileSync('git', ['-C', ROOT, ...a], { encoding: 'utf8' });
const jsonl = (p) => read(p).trim().split('\n').filter(Boolean).map((l) => JSON.parse(l));
const num = (n) => n.toLocaleString('en-US');
const compact = (n) => (n >= 1e6 ? `${(n / 1e6).toFixed(1)}M` : n >= 1e3 ? `${Math.round(n / 1e3)}K` : String(n));
const hhmm = (iso) => iso.slice(11, 16);

// Who closed a lemma. Three kinds, three colours (the first three slots of the site palette).
export const KINDS = {
  cloud: { k: 1, label: 'Cloud models (Claude)', short: 'cloud models' },
  lean: { k: 2, label: 'Lean’s own tactics, no model', short: 'Lean’s tactics' },
  local: { k: 3, label: 'Local models', short: 'local models' },
};
// The first four problems, whose lemmas went to different workers one by one. The later theorems were each proved in one go.
const PROBLEMS = ['erdos-1084-easy-upper-d2', 'erdos-889-v0-gt-1', 'erdos-269-infinite', 'erdos-835'];
const SWARM = 'lean/journal/swarm-1/attempts.jsonl';

// A proof file is closed when no `sorry` is left outside comments.
const open = (src) => /\bsorry\b/.test(src.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, ''));
const isLemma = (src) => /^(?:private )?(?:theorem|lemma) /m.test(src);

function kindOf(worker, model) {
  if (worker === 'lean-tactics') return 'lean';
  if (worker === 'cloud-outlines' || /cloud|claude/i.test(model)) return 'cloud';
  if (worker === 'assembler') throw new Error(`${SWARM}: an assembled lemma; decide in site-progress.mjs whom to credit`);
  return 'local';
}

// One worker of the swarm, or one model of a comparison run.
const tally = (rows, f) => {
  const by = new Map();
  for (const r of rows) { const k = f(r); if (!by.has(k)) by.set(k, []); by.get(k).push(r); }
  return by;
};
const sum = (rows, f) => rows.reduce((a, r) => a + (f(r) ?? 0), 0);
const MODEL = (m) => m.replace(/^user\./, '').replace(/-GGUF$/, '').replace(/-Q4_K_M$/, '').replace(/^Ternary-Bonsai-2_5-27B-GGUF-Ternary-Bonsai-2_5-27B-Q2_0-mtp$/, 'Ternary-Bonsai-2.5-27B')
  .replace(/^Ternary-Bonsai-2\.5-27B-GGUF.*$/, 'Ternary-Bonsai-2.5-27B').replace(/-/g, ' ').replace(/ (\d+(?:\.\d+)?B)/, ' $1');

export function progressData(problems, modules) {
  const swarm = jsonl(SWARM);
  const provedBy = new Map(swarm.filter((r) => r.result === 'proved').map((r) => [r.lemma, r]));
  const blobs = new Map();
  const blob = (c, f) => { const k = `${c}:${f}`; if (!blobs.has(k)) { try { blobs.set(k, git('show', k)); } catch { blobs.set(k, null); } } return blobs.get(k); };

  const rows = PROBLEMS.map((id) => {
    const p = problems.find((x) => x.id === id);
    const module = modules[id];
    const dir = `lean/LeanBoard/Proofs/${module}`;
    const lemmas = readdirSync(join(ROOT, dir)).filter((f) => f.endsWith('.lean')).sort().map((f) => {
      const path = `${dir}/${f}`;
      const src = read(path);
      if (!isLemma(src)) return null;
      const name = `${module}/${f.replace('.lean', '')}`;
      if (open(src)) return { name, open: true };
      // The first commit in which the file has no gap left.
      const commits = git('log', '--reverse', '--format=%H %cI %s', '--', path).trim().split('\n').map((l) => l.match(/^(\S+) (\S+) (.*)$/).slice(1));
      const [commit, at, subject] = commits.find(([c]) => { const s = blob(c, path); return s !== null && !open(s); }) ?? ['', '', ''];
      const swarmRow = provedBy.get(name);
      const kind = swarmRow ? kindOf(swarmRow.worker, swarmRow.model) : 'cloud';
      const how = swarmRow
        ? (kind === 'lean' ? 'Lean’s tactic list, in the swarm' : kind === 'cloud' ? 'Cloud planner (Claude Sonnet), in the swarm' : `${MODEL(swarmRow.model)}, in the swarm`)
        : subject.startsWith('Cloud planner proves') ? 'Cloud planner (Claude Sonnet), put in by hand'
        : 'Cloud models (Claude Opus, Sonnet, Haiku), in the first run';
      return { name, open: false, commit, at, kind, how };
    }).filter(Boolean);
    const closed = lemmas.filter((l) => !l.open);
    const st = status({ ...p, module });
    const statusText = st.id === 'checked' ? 'Proved: checked by the Lean kernel'
      : closed.length === lemmas.length ? 'All lemmas closed, full check pending'
      : `${lemmas.length - closed.length} lemmas open`;
    return { id, title: p.title, short: p.title.replace(/:.*$/, ''), checked: st.id === 'checked', statusText, lemmas, closed, elsewhere: p.elsewhere };
  });

  // Workers and models, in three groups: the swarm on open lemmas, and two comparisons on solved ones.
  const swarmWorkers = [...tally(swarm, (r) => r.worker)].map(([w, rs]) => ({
    name: w, kind: kindOf(w, rs[0].model), model: w === 'lean-tactics' ? 'no model' : w === 'cloud-outlines' ? 'Claude Sonnet' : MODEL(rs[0].model),
    attempts: rs.length, accepted: rs.filter((r) => r.result === 'proved').length,
    lemmas: new Set(rs.filter((r) => r.result === 'proved').map((r) => r.lemma)).size,
    dropped: rs.filter((r) => r.result === 'dropped').length, outlines: rs.filter((r) => r.result === 'sketched').length,
    tokens: w === 'cloud-outlines' ? null : sum(rs, (r) => r.tokens), replies: sum(rs, (r) => r.rounds), cutOff: sum(rs, (r) => r.cut_off),
  }));
  const order = ['lean-tactics', 'bfs-7b-steps', 'kimina-8b-a', 'kimina-8b-b', 'cloud-outlines'];
  swarmWorkers.sort((a, b) => (order.indexOf(a.name) + 99) % 99 - (order.indexOf(b.name) + 99) % 99);
  const lm1 = readdirSync(join(ROOT, 'lean/journal/local-models-1')).filter((f) => f.endsWith('.jsonl')).sort().map((f) => jsonl(`lean/journal/local-models-1/${f}`));
  const comparison = (list) => list.map((rs) => ({
    name: MODEL(rs[0].model), kind: 'local', attempts: rs.length, accepted: rs.filter((r) => r.proved).length,
    lemmas: new Set(rs.filter((r) => r.proved).map((r) => r.lemma)).size, provedNames: [...new Set(rs.filter((r) => r.proved).map((r) => r.lemma.split('/')[1]))],
    tokens: sum(rs, (r) => r.tokens),
  }));
  const workstation = comparison(lm1);
  const laptop = comparison([...tally(jsonl('lean/journal/local-models-laptop/results.jsonl'), (r) => r.model).values()]);
  // Tokens of the cloud models in the first runs, from each run's trace.
  const firstRuns = rows.map((r) => {
    const dir = readdirSync(join(ROOT, 'lean/journal')).map((d) => `lean/journal/${d}`)
      .find((d) => existsSync(join(ROOT, d, 'run.json')) && JSON.parse(read(`${d}/run.json`)).problem === r.id
        || existsSync(join(ROOT, d, 'steps.json')) && JSON.parse(read(`${d}/steps.json`)).problem === r.id);
    return { name: r.short, kind: 'cloud', tokens: dir ? sum(jsonl(`${dir}/spans.jsonl`), (s) => s.attributes.tokens_total) : 0 };
  });
  // Every theorem with a proof here: its size, and the first commit in which none of its files had a gap.
  const theorems = problems.filter((p) => status({ ...p, module: modules[p.id] }).id === 'checked').map((p) => {
    const m = modules[p.id], dir = `lean/LeanBoard/Proofs/${m}`;
    const files = [`${dir}.lean`, ...(existsSync(join(ROOT, dir)) ? readdirSync(join(ROOT, dir)).filter((f) => f.endsWith('.lean')).map((f) => `${dir}/${f}`) : [])];
    const closed = files.map((f) => {
      const commits = git('log', '--reverse', '--format=%H %cI', '--', f).trim().split('\n').map((l) => l.split(' '));
      return commits.find(([c]) => { const s = blob(c, f); return s !== null && !open(s); });
    });
    const [commit, at] = closed.reduce((a, b) => (Date.parse(b[1]) > Date.parse(a[1]) ? b : a));
    const srcs = files.map(read);
    return { id: p.id, title: p.title, made: p.elsewhere.made, checkedAt: p.check.checkedAt, commit, at: new Date(at).toISOString(), files: files.length,
      lines: srcs.reduce((a, s) => a + s.trimEnd().split('\n').length, 0),
      lemmas: srcs.reduce((a, s) => a + declarations(s).filter((d) => d.kind === 'theorem' || d.kind === 'lemma').length, 0) };
  }).sort((a, b) => a.at.localeCompare(b.at) || a.title.localeCompare(b.title));
  const checkCommit = git('log', '-1', '--format=%H', '--', 'lean/check-report.json').trim();
  const latest = [...rows.flatMap((r) => r.closed.map((l) => l.at)), ...swarm.map((r) => r.at)].sort().pop();
  const latestClosed = rows.flatMap((r) => r.closed.map((l) => l.at)).sort((a, b) => Date.parse(a) - Date.parse(b)).pop();
  return { rows, theorems, checkCommit, latestClosed, swarmWorkers, workstation, laptop, firstRuns, latest, swarmLemmas: new Set(swarm.map((r) => r.lemma).filter((l) => !l.startsWith('sub/'))).size };
}

// ---- pieces --------------------------------------------------------------------------------------

const legend = (kinds) => `<p class="legend">${kinds.map((k) => `<span><i class="k${KINDS[k].k}"></i>${KINDS[k].label}</span>`).join('')}</p>`;

// A thin bar split into parts: closed lemmas by kind, then the open ones.
function split(r) {
  const n = r.lemmas.length;
  const parts = Object.keys(KINDS).map((k) => [k, r.closed.filter((l) => l.kind === k).length]).filter(([, c]) => c);
  const open = n - r.closed.length;
  const label = `${r.short}: ${parts.map(([k, c]) => `${c} closed by ${KINDS[k].short}`).join(', ')}${open ? `, ${open} open` : ''}, of ${n} lemmas.`;
  return `<span class="split" role="img" aria-label="${esc(label)}">${parts.map(([k, c]) => `<span class="k${KINDS[k].k}" style="flex:${c}"></span>`).join('')}${open ? `<span class="rest" style="flex:${open}"></span>` : ''}</span>`;
}

// Horizontal bars, grouped. Each row: name, a bar (with an optional solid part), one number.
function bars({ label, groups, max, value, part, whole, tip }) {
  const pct = (v) => ((v / max) * 100).toFixed(2);
  return `<div class="hbars" role="img" aria-label="${esc(label)} The table below has the same numbers.">
${groups.map(([title, list]) => `<p class="hgroup">${esc(title)}</p>
${list.map((w) => {
    const v = whole(w);
    const bar = v === null ? '' : `<span class="hb k${KINDS[w.kind].k}${part ? ' faint' : ''}" style="width:${pct(v)}%"></span>${part && part(w) ? `<span class="hb k${KINDS[w.kind].k}" style="width:${pct(part(w))}%"></span>` : ''}`;
    return `<div class="hrow" tabindex="0"><span class="name">${esc(w.name)}</span><span class="htrack">${bar}<span class="tip">${esc(tip(w))}</span></span><span class="val">${value(w)}</span></div>`;
  }).join('\n')}`).join('\n')}
</div>`;
}

// Cumulative closed lemmas over one day, stacked by kind. Static SVG; hover or focus a dot for its step.
function timeline(rows) {
  const events = rows.flatMap((r) => r.closed.map((l) => ({ ...l, problem: r.short }))).sort((a, b) => a.at.localeCompare(b.at) || a.name.localeCompare(b.name));
  const total = rows.reduce((a, r) => a + r.lemmas.length, 0);
  const W = 440, H = 230, L = 34, R = 14, T = 26, B = 34;
  const midnight = Date.parse(`${events[0].at.slice(0, 10)}T00:00:00Z`); // hours count on past 24
  const hour = (iso) => (Date.parse(iso) - midnight) / 3600e3;
  const h0 = Math.floor(hour(events[0].at)), h1 = Math.ceil(hour(events.at(-1).at) + 0.25);
  const x = (h) => L + ((h - h0) / (h1 - h0)) * (W - L - R);
  const ymax = Math.ceil(total / 10) * 10;
  const y = (v) => T + (1 - v / ymax) * (H - T - B);
  // Steps: after each moment, the count of each kind.
  const kinds = Object.keys(KINDS);
  const moments = [...new Set(events.map((e) => e.at))];
  const counts = { cloud: 0, lean: 0, local: 0 };
  const steps = [{ h: h0, c: { ...counts } }];
  for (const m of moments) { for (const e of events.filter((x) => x.at === m)) counts[e.kind]++; steps.push({ h: hour(m), c: { ...counts }, at: m }); }
  steps.push({ h: h1, c: { ...counts } });
  const level = (c, upto) => kinds.slice(0, upto + 1).reduce((a, k) => a + c[k], 0);
  const path = (i) => steps.map((s, j) => `${j ? `H${x(s.h).toFixed(1)}V` : `M${x(s.h).toFixed(1)} `}${y(level(s.c, i)).toFixed(1)}`).join('');
  // A kind's line starts where its first lemma closes, so it does not hide the line below it.
  const line = (i) => { const k = kinds[i]; const from = i ? steps.findIndex((s) => s.c[k] > 0) : 0;
    return steps.slice(from).map((s, j) => `${j ? `H${x(s.h).toFixed(1)}V` : `M${x(s.h).toFixed(1)} `}${y(level(s.c, i)).toFixed(1)}`).join(''); };
  const area = (i) => `${path(i)}V${y(i ? level(steps.at(-1).c, i - 1) : 0).toFixed(1)}${[...steps].reverse().map((s, j) => `${j ? `V${y(i ? level(s.c, i - 1) : 0).toFixed(1)}H` : 'H'}${x(s.h).toFixed(1)}`).join('')}Z`;
  const ticksX = []; for (let h = h0; h <= h1; h += 2) ticksX.push(h);
  const ticksY = []; for (let v = 0; v <= ymax; v += 10) ticksY.push(v);
  const used = kinds.filter((k) => events.some((e) => e.kind === k));
  const swarmStart = events.find((e) => e.how.includes('swarm'));
  return `<div class="scroll"><svg class="tl" viewBox="0 0 ${W} ${H}" role="img" aria-label="Lemmas closed on 20 and 21 December 2026, counted up and coloured by who closed them. ${events.length} of ${total} were closed by ${hhmm(events.at(-1).at)} UTC. The table below has every lemma.">
${ticksY.map((v) => `<line class="grid" x1="${L}" x2="${W - R}" y1="${y(v)}" y2="${y(v)}"/><text x="${L - 6}" y="${y(v) + 4}" text-anchor="end">${v}</text>`).join('')}
${ticksX.map((h) => `<text x="${x(h)}" y="${H - B + 16}" text-anchor="middle">${String(h % 24).padStart(2, '0')}:00</text>`).join('')}
<text x="${W - R}" y="${H - 4}" text-anchor="end">hour, UTC</text>
<line class="ref" x1="${L}" x2="${W - R}" y1="${y(total)}" y2="${y(total)}"/><text x="${L + 4}" y="${y(total) - 5}">${total} lemmas in the four plans</text>
${swarmStart ? `<line class="mark" x1="${x(hour(swarmStart.at))}" x2="${x(hour(swarmStart.at))}" y1="${y(total) + 4}" y2="${H - B}"/><text x="${x(hour(swarmStart.at)) - 4}" y="${y(total) + 34}" text-anchor="end">swarm starts</text>` : ''}
${used.map((k) => `<path class="wash k${KINDS[k].k}" d="${area(kinds.indexOf(k))}"/>`).join('')}
${used.map((k) => `<path class="line c${KINDS[k].k}" d="${line(kinds.indexOf(k))}"/>`).join('')}
<line class="axis" x1="${L}" x2="${W - R}" y1="${y(0)}" y2="${y(0)}"/>
${steps.filter((s) => s.at).map((s) => {
    const here = events.filter((e) => e.at === s.at);
    const tip = `${hhmm(s.at)} UTC: ${here.map((e) => `${e.name.split('/')[1]} (${e.problem})`).join(', ')}, by ${[...new Set(here.map((e) => KINDS[e.kind].short))].join(' and ')}. ${level(s.c, 2)} closed in all.`;
    return `<circle class="pt c${KINDS[here.at(-1).kind].k}" tabindex="0" cx="${x(s.h).toFixed(1)}" cy="${y(level(s.c, 2)).toFixed(1)}" r="4"><title>${esc(tip)}</title></circle>`;
  }).join('\n')}
<text class="end" x="${x(steps.at(-1).h) - 2}" y="${y(level(steps.at(-1).c, 2)) - 8}" text-anchor="end">${level(steps.at(-1).c, 2)}</text>
</svg></div>
${legend(used)}`;
}

// Theorems finished, counted up over the days. A static step line; the table has every theorem.
function finished(list) {
  const W = 640, H = 210, L = 30, R = 16, T = 18, B = 30;
  const t0 = Date.parse(`${list[0].at.slice(0, 10)}T00:00:00Z`), t1 = Math.ceil(Date.parse(list.at(-1).at) / 864e5) * 864e5;
  const x = (t) => L + ((t - t0) / (t1 - t0)) * (W - L - R), top = Math.ceil(list.length / 5) * 5, y = (v) => T + (1 - v / top) * (H - T - B);
  const at = [...new Set(list.map((l) => l.at))].map((a) => ({ a, t: Date.parse(a), here: list.filter((l) => l.at === a), n: list.filter((l) => l.at <= a).length }));
  const days = []; for (let d = t0; d < t1; d += 864e5) days.push(d);
  return `<div class="scroll"><svg class="tl wide" viewBox="0 0 ${W} ${H}" role="img" aria-label="Theorems finished from ${fullDay(list[0].at)} to ${fullDay(list.at(-1).at)}, counted up to ${list.length}. The table below has every theorem.">
${[0, 5, 10, 15, 20, 25].filter((v) => v <= top).map((v) => `<line class="grid" x1="${L}" x2="${W - R}" y1="${y(v)}" y2="${y(v)}"/><text x="${L - 6}" y="${y(v) + 4}" text-anchor="end">${v}</text>`).join('')}
${days.map((d) => `<line class="grid" x1="${x(d)}" x2="${x(d)}" y1="${T}" y2="${H - B}"/><text x="${x(d + 432e5)}" y="${H - B + 18}" text-anchor="middle">${new Date(d).getUTCDate()} December</text>`).join('')}
<path class="line c1" d="M${L} ${y(0)}${at.map((s) => `H${x(s.t).toFixed(1)}V${y(s.n).toFixed(1)}`).join('')}"/>
${at.map((s) => `<circle class="pt c1" tabindex="0" cx="${x(s.t).toFixed(1)}" cy="${y(s.n).toFixed(1)}" r="4"><title>${esc(`${fullDay(s.a)}, ${hhmm(s.a)} UTC: ${s.here.map((l) => l.title).join('; ')}. ${s.n} in all.`)}</title></circle>`).join('\n')}
<text class="end" x="${x(at.at(-1).t) - 9}" y="${y(list.length) - 4}" text-anchor="end">${list.length}</text></svg></div>`;
}

// ---- the page ------------------------------------------------------------------------------------

export function progress(d, shell) {
  const all = d.rows.flatMap((r) => r.lemmas);
  const closed = all.filter((l) => !l.open);
  const by = (k) => closed.filter((l) => l.kind === k).length;
  const swarmLocal = d.swarmWorkers.filter((w) => w.kind === 'local');
  const localAttempts = sum(swarmLocal, (w) => w.attempts), localAccepted = sum(swarmLocal, (w) => w.accepted);
  const firstRun = closed.filter((l) => l.how.includes('first run')).length, planner = closed.filter((l) => l.how.startsWith('Cloud planner')).length;
  const F = JSON.parse(read('lean/findings.json')), done = d.theorems;
  const end = [d.latest, done.at(-1).at].sort((a, b) => Date.parse(a) - Date.parse(b)).pop(), day = fullDay(end);
  const tile = (v, l) => `<div><dt>${l}</dt><dd>${v}</dd></div>`;
  const ws = d.workstation, lap = d.laptop;
  const wsLemmas = ws.reduce((a, w) => a + w.lemmas, 0);
  const lapAttempts = sum(lap, (w) => w.attempts), lapAccepted = sum(lap, (w) => w.accepted);
  const groups = [
    [`The swarm, on the ${d.swarmLemmas} open lemmas of Erdős 269 and 835`, d.swarmWorkers],
    ['Comparison on 10 lemmas already proved, one workstation', ws],
    ['The same 10 lemmas on a laptop (RTX 3070, 8 GB)', lap],
  ];
  const allWorkers = groups.flatMap(([, l]) => l);
  const cut = d.swarmWorkers.filter((w) => w.kind === 'local');

  const body = `<main id="main">
<div class="hero"><div class="motif">${read('lean/motifs/choice-tree.svg').replace(/^<svg [^>]*>/, '<svg viewBox="0 0 160 100" role="img" aria-label="A tree of choices: a goal, its plans, and the lemmas each plan needs." focusable="false">').trim()}</div><div>
<p class="kicker">Progress</p><h1>What is finished, and who did it</h1></div></div>
<p class="lead">${done.length} known theorems have a Lean proof here that the kernel replayed. This page says when each was finished and who wrote it. Then it says what is slow today, and looks closely at the first four, where different models worked lemma by lemma.</p>
<p class="small">${origin('measured')} All counts and times on this page are our own. <a href="/findings/">What we found, and how it compares</a> puts the results beside the work of others.</p>
<p class="small">Data up to ${day}, ${hhmm(end)} UTC, read from the repository when the site was built: the lemma files and their history, and the journals.</p>
<nav class="onpage" aria-label="On this page"><a href="#finished">All theorems</a><a href="#slow">What is slow today</a><a href="#problems">The first four</a><a href="#elsewhere">Here and elsewhere</a><a href="#time">Over time</a><a href="#workers">Attempts</a><a href="#tokens">Tokens</a><a href="#cutoff">Cut off</a><a href="#learned">What we learned</a></nav>

<h2 id="finished">All theorems, and when they were finished</h2>
<p>Between ${fullDay(done[0].at)} and ${fullDay(done.at(-1).at)}. Together the proofs have ${num(sum(done, (t) => t.lines))} lines and ${num(sum(done, (t) => t.lemmas))} lemmas and theorems. The curve says how fast known mathematics can be written down again. It does not say how fast new mathematics could be found.</p>
${finished(done)}
<details><summary>Every theorem, with its date and its author</summary><div class="scroll"><table><thead><tr><th>Theorem</th><th>Finished (UTC)</th><th>Lines</th><th>Lemmas and theorems</th><th>How it was made</th><th>Commit</th></tr></thead><tbody>
${[...done].reverse().map((t) => `<tr><td><a href="/p/${t.id}/">${esc(t.title)}</a></td><td>${new Date(t.at).getUTCDate()} December, ${hhmm(t.at)}</td><td>${num(t.lines)}</td><td>${t.lemmas}</td><td>${esc(t.made)}</td><td><a href="${REPO}/commit/${t.commit}">${t.commit.slice(0, 7)}</a></td></tr>`).join('\n')}
</tbody></table></div></details>
<p class="small">“Finished” is the time of the first commit in which no file of the proof has a gap. Several theorems were often committed together, so the steps are higher than the work was sudden. The full check of all of them was last run on ${fullDay(done[0].checkedAt)}.</p>

<h2 id="slow">What is slow today</h2>
<p>We time every step, and then work on the largest share. While a proof is written, Lean is no longer the slow part. In ${F.prove.writer.runs} timed runs the agent spent ${F.prove.writer.parts.map(([l, v]) => `${v} % on ${{ Writing: 'writing', Thinking: 'thinking', Lean: 'waiting for Lean' }[l]}`).join(', ')}.</p>
<div class="split thick" role="img" aria-label="${F.prove.writer.parts.map(([l, v]) => `${l} ${v} %`).join(', ')}.">${F.prove.writer.parts.map(([, v], i) => `<span class="k${i + 1}" style="flex:${v}"></span>`).join('')}</div>
<p class="legend">${F.prove.writer.parts.map(([l, v], i) => `<span><i class="k${i + 1}"></i>${l}, ${v} %</span>`).join('')}</p>
<ul>
<li><strong>Writing.</strong> The model writes about ${F.prove.writer.tokensPerSecond} tokens a second whatever it does, so the time is the length of the proof. Several agents on separate parts are faster and cost more tokens.</li>
<li><strong>What comes after the proof.</strong> The proof of de la Vallée-Poussin’s region took about a minute and a half with three agents. The full check of all proofs, with the false ones that it must refuse, then took about ${F.speed.full.minutesNow} minutes.</li>
<li><strong>Not search.</strong> A better search for lemmas finds more of them and has not made a proof faster. <a href="/findings/#proving">The blind runs, with the predictions that failed</a>.</li>
<li><strong>What cannot be hurried.</strong> A person has to read the statements.</li>
</ul>
<p class="small">These are single runs on one computer. The numbers and how they were taken: <a href="${REPO}/blob/main/plan/bottlenecks.md">plan/bottlenecks.md</a>.</p>

<h2 id="problems">The first four problems, lemma by lemma</h2>
<p>Four Erdős problems came first, on 20 and 21 December. Each proof was split into lemmas, and cloud models, local models and Lean’s own tactics worked on them. Everything from here to the end of the page is about those two days.</p>
<dl class="tiles">
${tile(`${closed.length} of ${all.length}`, 'lemmas closed')}
${tile(num(by('cloud')), 'closed by cloud models')}
${tile(num(by('lean')), 'closed by Lean’s own tactics')}
${tile(num(by('local')), 'closed by local models')}
${tile(`${localAccepted} of ${num(localAttempts)}`, 'local-model attempts in the swarm that Lean accepted')}
</dl>

<h3>Each problem</h3>
<p>A problem counts as proved only when the checker has replayed the whole proof in the Lean kernel. Closing every lemma is not enough.</p>
${legend(Object.keys(KINDS))}
<div class="probs">
${d.rows.map((r) => `<div class="prob"><p><a href="/p/${r.id}/">${esc(r.short)}</a> <span class="chip ${r.checked ? 's-checked' : 's-progress'}">${esc(r.statusText)}</span></p>
${split(r)}<p class="small">${r.closed.length} of ${r.lemmas.length} lemmas closed. ${Object.keys(KINDS).map((k) => [k, r.closed.filter((l) => l.kind === k)]).filter(([, l]) => l.length)
    .map(([k, l]) => `${l.length} by ${KINDS[k].short}`).join(', ')}.${r.lemmas.length > r.closed.length ? ` Open: ${r.lemmas.filter((l) => l.open).map((l) => `<code>${esc(l.name.split('/')[1])}</code>`).join(', ')}.` : ''}</p></div>`).join('\n')}
</div>
<details><summary>Every lemma, with who closed it and when</summary><div class="scroll"><table><thead><tr><th>Lemma</th><th>Closed</th><th>By</th><th>Commit</th></tr></thead><tbody>
${all.map((l) => `<tr><td><code>${esc(l.name)}</code></td><td>${l.open ? 'open' : `${hhmm(l.at)} UTC`}</td><td>${l.open ? '–' : esc(l.how)}</td><td>${l.open ? '–' : `<a href="${REPO}/commit/${l.commit}">${l.commit.slice(0, 7)}</a>`}</td></tr>`).join('\n')}
</tbody></table></div></details>
<p class="small">“Closed” means the lemma’s file has no gap left and Lean accepted it with the trusted statement and the three standard axioms. The time is that of the first commit without a gap. In the first runs, a cloud planner (Claude Opus) wrote the plan and cloud provers (Claude Opus, Sonnet or Haiku) closed lemmas; some lemmas were closed in the plan itself.</p>

<h2 id="elsewhere">Made here, and what exists elsewhere</h2>
<p>All four results were known before, on paper. What we made here is the Lean proof. This table says whether we know of another Lean proof. <a href="/findings/#theorems">The same for all theorems</a>.</p>
<div class="scroll"><table><thead><tr><th>Problem</th><th>Made here by</th><th>Lean proofs elsewhere</th></tr></thead><tbody>
${d.rows.map((r) => `<tr><td><a href="/p/${r.id}/#elsewhere">${esc(r.short)}</a></td><td>${Object.keys(KINDS).map((k) => [k, r.closed.filter((l) => l.kind === k).length]).filter(([, c]) => c).map(([k, c]) => `${KINDS[k].short} (${c} ${c === 1 ? 'lemma' : 'lemmas'})`).join(', ')}</td><td><strong>${esc(FORMAL[r.elsewhere.formal])}.</strong> ${esc(r.elsewhere.text)}</td></tr>`).join('\n')}
</tbody></table></div>

<h2 id="time">Lemmas closed over time</h2>
<p>The first runs closed ${firstRun} lemmas on the morning of 20 December. The local swarm then worked on the ${d.swarmLemmas} open lemmas from 20:18 UTC, and closed one with Lean’s tactics. Then a cloud planner (Claude Sonnet) joined it and closed ${planner}, the last at ${hhmm(d.latestClosed)} UTC on ${fullDay(d.latestClosed)}. Four of its proofs waited between 45 minutes and two hours: they were refused because of out-of-date compiled files on our side, and accepted unchanged later.</p>
${timeline(d.rows)}

<h2 id="workers">Attempts, and how many Lean accepted</h2>
<p>Each bar is a worker’s attempts; the solid part is the attempts Lean accepted. The comparison runs used lemmas that cloud models had already proved, so a success there re-proves a known lemma and closes nothing new.</p>
${legend(['cloud', 'lean', 'local'])}
${bars({
    label: 'Attempts per worker or model, and how many Lean accepted.',
    groups, max: Math.max(...allWorkers.map((w) => w.attempts)), whole: (w) => w.attempts, part: (w) => w.accepted,
    value: (w) => `${w.accepted} of ${w.attempts}`,
    tip: (w) => `${w.name}: ${w.attempts} attempts, ${w.accepted} accepted, ${w.lemmas} different ${w.lemmas === 1 ? 'lemma' : 'lemmas'}`,
  })}
<details><summary>The same numbers as a table</summary><div class="scroll"><table><thead><tr><th>Worker or model</th><th>Run</th><th>Kind</th><th>Attempts</th><th>Accepted</th><th>Lemmas proved</th><th>Tokens</th></tr></thead><tbody>
${groups.map(([g, list], i) => list.map((w) => `<tr><td>${esc(w.name)}${w.model && w.model !== w.name ? ` (${esc(w.model)})` : ''}</td><td>${['swarm', 'workstation', 'laptop'][i]}</td><td>${esc(KINDS[w.kind].label)}</td><td>${w.attempts}</td><td>${w.accepted}</td><td>${w.lemmas}${w.provedNames?.length ? ` (${w.provedNames.map(esc).join(', ')})` : ''}</td><td>${w.tokens === null ? 'not recorded' : num(w.tokens)}</td></tr>`).join('\n')).join('\n')}
</tbody></table></div></details>
<ul>
<li>In the swarm, the local models (BFS-Prover 7B and two Kimina 8B workers) made ${num(localAttempts)} attempts. They proved none of the ${d.swarmLemmas} lemmas. Kimina handed in four outlines. Two were withdrawn because a gap was the whole lemma again; one split <code>TailLcmOne</code> into four smaller lemmas, and one split one of those again.</li>
<li>BFS-Prover proved one of those four smaller lemmas. The cloud planner had closed <code>TailLcmOne</code> itself seconds earlier, so the piece was not needed and is not counted as a closed lemma.</li>
<li>Lean’s own tactic list closed <code>EvenDerangement4</code>, with no model. The cloud planner had noted that the kernel can decide it.</li>
<li>In the workstation comparison, local models re-proved ${wsLemmas} of the 10 known lemmas: ${ws.map((w) => `${esc(w.name)} ${w.provedNames.map((n) => `<code>${esc(n)}</code>`).join(' and ')}`).join('; ')}. On the laptop: ${lapAccepted} of ${lapAttempts} attempts, with a control in which Lean accepted all 10 finished proofs.</li>
<li>The cloud planner’s ${d.swarmWorkers.find((w) => w.name === 'cloud-outlines').attempts} answers include ones refused only because a file they import was not yet compiled; they were handed in again unchanged.</li>
</ul>

<h2 id="tokens">Tokens spent</h2>
<p>Tokens are the words and pieces of words a model reads and writes. The swarm’s cloud planner did not record its tokens, so it has no bar. Lean’s tactics use none. The tokens of the session that coordinates the agents are not counted anywhere.</p>
${bars({
    label: 'Tokens spent per worker or model.',
    groups: [['The first runs, cloud models, per problem', d.firstRuns], ...groups.map(([t, l]) => [t, l.filter((w) => w.kind !== 'lean')])],
    max: Math.max(...[...d.firstRuns, ...allWorkers].map((w) => w.tokens ?? 0)), whole: (w) => w.tokens,
    value: (w) => (w.tokens === null ? 'not recorded' : compact(w.tokens)),
    tip: (w) => `${w.name}: ${w.tokens === null ? 'tokens not recorded' : `${num(w.tokens)} tokens`}`,
  })}
<details><summary>The same numbers as a table</summary><div class="scroll"><table><thead><tr><th>Worker or model</th><th>Tokens</th></tr></thead><tbody>
${[...d.firstRuns.map((w) => [`${w.name}, first run (cloud)`, w.tokens]), ...allWorkers.filter((w) => w.kind !== 'lean').map((w) => [w.name, w.tokens])]
    .map(([n, t]) => `<tr><td>${esc(n)}</td><td>${t === null ? 'not recorded' : num(t)}</td></tr>`).join('\n')}
</tbody></table></div></details>

<h2 id="cutoff">Replies cut off</h2>
<p>A reply is cut off when the model reaches its length limit before it finishes; then no proof is handed in. Only the swarm records this per reply.</p>
${bars({
    label: 'Replies cut off at the length limit, per local worker in the swarm.',
    groups: [['The swarm’s local workers', cut]], max: 1, whole: () => 1, part: (w) => w.cutOff / w.replies,
    value: (w) => `${w.cutOff} of ${num(w.replies)}`,
    tip: (w) => `${w.name}: ${w.cutOff} of ${num(w.replies)} replies cut off`,
  })}
<details><summary>The same numbers as a table</summary><div class="scroll"><table><thead><tr><th>Worker</th><th>Model</th><th>Replies</th><th>Cut off</th><th>Reply limit</th></tr></thead><tbody>
${cut.map((w) => `<tr><td>${esc(w.name)}</td><td>${esc(w.model)}</td><td>${num(w.replies)}</td><td>${w.cutOff}</td><td>${w.name.startsWith('bfs') ? '200 tokens, one proof step each' : '11,000 tokens, 7,000 of them for thinking'}</td></tr>`).join('\n')}
</tbody></table></div></details>
<ul>
<li>Each bar is all of a worker’s replies; the solid part is the share cut off. BFS-Prover writes one short proof step per reply, so its replies are many and never reach the limit.</li>
<li>Not recorded per reply, so not in the chart: in the workstation comparison, 14 of Ternary-Bonsai 27B’s 18 attempts used exactly the tokens of three replies cut off at 16,000; on the laptop, about half of Pythagoras-Prover 4B’s replies at 4,000 tokens, and some of Goedel-Prover V2 8B’s at 8,000, were cut off. Ternary-Bonsai 8B was taken out of the swarm after all ten of its trial replies were cut off.</li>
</ul>

<section class="learned" id="learned"><h2>What we learned in those two days</h2>
<ul>
<li><strong>The harness works.</strong> Lean checks every answer, the harness writes the proof into the file so no model can change the statement, every accepted proof is credited to whoever wrote it, and answers that cheat or still have gaps are refused.</li>
<li><strong>Small local models alone rarely closed the lemmas of these four known results.</strong> On the ${d.swarmLemmas} open lemmas they closed none, and one small piece of a lemma. Lean’s own tactics closed one lemma, and a cloud planner closed the other ${planner}.</li>
<li><strong>Splitting a lemma into smaller gap lemmas is in place.</strong> A worker may hand in an outline; Lean checks it, each gap becomes a lemma any worker can take, and the pieces are checked again when put together.</li>
<li><strong>A first version of CentiLEAN’s search rules now chooses what the swarm works on.</strong> It started when only a few lemmas were left, so this run cannot show whether it helps. It also held back <code>SummableLcm</code>, whose proof was right, because our own out-of-date files had made it fail too often. <a href="/centilean/">Read the proposal</a>.</li>
<li><strong>A check that runs out of memory may be asking for too much at once.</strong> The full check of Erdős 269 and 835 was stopped at 16 GiB, and we first blamed the limit. In fact our checker had the kernel replay every file of a proof at the same time, each with its own copy of Mathlib. Replaying them in turn fits in the same 16 GiB.</li>
<li><strong>Since then</strong>, one loaded Lean serves all checks, and cloud agents write whole proofs with it. No local model has contributed to a theorem since.</li>
</ul></section>

<p class="small">Raw data: <a href="${REPO}/tree/main/lean/journal/swarm-1">the swarm’s journal</a>, <a href="${REPO}/tree/main/lean/journal/local-models-1">the workstation comparison</a>, <a href="${REPO}/tree/main/lean/journal/local-models-laptop">the laptop run</a>.</p>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: 'Progress · Lean progress board', description: `When each of ${done.length} known theorems was proved in Lean here, who wrote the proofs, what the attempts cost, and what is slow today.`, current: '/progress/', themed: true, assets: ['/findings.css'], style: accentStyle({ accent: '#455a64', accentDark: '#b0c4ce' }), body });
}
