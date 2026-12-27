// The page /findings/: what was found here, and how it compares with the work of others. Also the pieces that it shares with
// the home page: the large result cards and the call for people to read statements.
// Numbers and references come from lean/findings.json; counts and "elsewhere" are read from the repository at build time.
import { existsSync } from 'node:fs';
import { join } from 'node:path';
import { math } from './proof-page.mjs';
import { ROOT, REPO, FORMAL, ORIGIN, read, esc, status, accentStyle, motif, picture, origin } from './site-lib.mjs';

export const findings = () => JSON.parse(read('lean/findings.json'));
// "23 December 2026" on every computer: a Node with only the American locale would write "December 23, 2026".
const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
export const day = (iso) => { const d = new Date(iso); return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()]} ${d.getUTCFullYear()}`; };
// Some days in one phrase: "23 and 27 December 2026", "30 December 2026 and 2 January 2027".
export function days(list) {
  const all = [...new Set(list.map((d) => d.slice(0, 10)))].sort();
  return all.map((d, i) => { const next = all[i + 1]; return next?.slice(0, 7) === d.slice(0, 7) ? String(Number(d.slice(8))) : day(d); })
    .reduce((s, d, i) => (i === 0 ? d : `${s}${i === all.length - 1 ? ' and' : ','} ${d}`), '');
}
// Plain text with formulas between dollar signs.
const tex = (s) => s.split('$').map((t, i) => (i % 2 ? math(t) : esc(t))).join('');
const num = (n) => n.toLocaleString('en-US');
const pct = (x) => `${(100 * x).toFixed(1)} %`;
const pts = (x) => `${x < 0 ? '−' : '+'}${Math.abs(100 * x).toFixed(1)}`;
const words = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve'];
// How many of the checked theorems have a Lean proof elsewhere, all of it or a part, and for how many we found none.
// Every checked theorem is in exactly one group, so that the numbers in the sentence add up to the number of proofs.
const GROUPS = [
  [['exists', 'stronger'], () => 'the same result, or a stronger one, is proved in Lean elsewhere'],
  [['part'], () => 'we found only a part, or a special case, in Lean elsewhere'],
  [['none'], () => 'we found no other Lean proof'],
  [['unknown'], () => 'we have not searched yet'],
];
export function elsewhereCounts(problems) {
  const list = problems.filter((p) => status(p).id === 'checked');
  for (const p of list) if (!GROUPS.some(([k]) => k.includes(p.elsewhere.formal))) throw new Error(`${p.id}: "${p.elsewhere.formal}" is in no group of the sentence about proofs elsewhere`);
  return GROUPS.map(([k]) => list.filter((p) => k.includes(p.elsewhere.formal)).length);
}
export function noneFound(problems) {
  const counts = elsewhereCounts(problems);
  return GROUPS.map(([, say], i) => [counts[i], say]).filter(([n]) => n).map(([n, say], i) => `For ${word(n)}${i ? '' : ' of them'} ${say()}.`).join(' ');
}
export const word = (n) => words[n] ?? num(n);
const upper = (s) => s[0].toUpperCase() + s.slice(1);
// Where a number comes from: a file of this repository or a page elsewhere.
const src = (s, where) => /^https:/.test(s) ? `<a href="${esc(s)}">${esc(where ?? s.replace('https://', ''))}</a>` : `<a href="${REPO}/blob/main/${s}">${esc(where ?? s)}</a>`;

// ---- the call for human review -------------------------------------------------------------------
// The guide is the page /human-needed/, made by scripts/site-review.mjs, which exports reviewBadge(problemId). When that file is there,
// the links and badges below appear by themselves. Without it, readers are sent to the issues of the repository.
const REVIEW = join(ROOT, 'scripts/site-review.mjs');
const review = existsSync(REVIEW) ? await import('./site-review.mjs') : null;
export const reviewHref = review ? '/human-needed/' : `${REPO}/issues`;
export const badge = (id) => review?.reviewBadge?.(id) ?? '';
export function reviewed(problems) { return problems.filter((p) => p.check && p.review).length; }
export function unread(problems) {
  const n = reviewed(problems), all = problems.filter((p) => status(p).id === 'checked').length;
  return n ? `A person has reviewed ${word(n)} of the ${all} Lean statements.` : 'No person has reviewed these Lean statements for this project yet.';
}
export function reviewCall(problems) {
  const easy = review?.easyOnes() ?? 0;
  return `<aside class="call" aria-labelledby="call-h"><div><h2 id="call-h">Human Needed</h2>
<p><strong>${unread(problems)}</strong> Lean checks each proof. It cannot check that the Lean statement says what the theorem means. For that we need people.${easy ? ` ${upper(word(easy))} of the statements need${easy === 1 ? 's' : ''} only school maths.` : ''}</p></div>
<p><a class="go" href="${reviewHref}">${review ? 'See what is waiting' : 'Tell us what is wrong'}</a>${review ? '' : '<br><span class="small">Opens the issues on GitHub. A guide is being written.</span>'}</p></aside>`;
}

// ---- shared with the home page -------------------------------------------------------------------
export const legendOrigin = () => `<dl class="words">${Object.keys(ORIGIN).map((k) => `<div><dt>${origin(k)}</dt><dd>${esc(ORIGIN[k].text)}</dd></div>`).join('')}</dl>`;

export function resultCard(f, p, t, done, later) {
  const pic = picture(p.id, f.size ? '(min-width:50rem) 32rem, 100vw' : '(min-width:50rem) 21rem, 100vw', true);
  return `<article class="result themed${f.size ? ' big' : ''}" style="${accentStyle(t)}">
${pic || `<div class="motif">${motif(t)}</div>`}
<div class="rbody"><h3><a href="/p/${p.id}/">${esc(f.title)}</a></h3>
<p class="st">${tex(f.statement)}</p>
<p>${origin('known')} ${tex(f.known)}</p>
<p>${origin('here')} ${tex(f.ours)}${done ? ` Finished on ${day(done.at)}.` : ''} </p>
<p><strong>In Lean elsewhere:</strong> ${esc(FORMAL[p.elsewhere.formal])}.${later ? ` ${esc(later)}` : ''}</p>
<p class="small">${esc(f.why)}</p>
<p class="rlinks"><a href="/p/${p.id}/">The proof, explained<span class="vh">: ${esc(f.title)}</span></a> <a href="${esc(f.outside[1])}">${esc(f.outside[0])}</a> ${badge(p.id)}</p></div></article>`;
}

// ---- charts: HTML bars, each with a table --------------------------------------------------------
// One bar for each row, from 0 to 100 %. `ci` draws the 95 % interval as a thin line. Ours has the colour, the others are grey.
const recallChart = (title, rows, key) => `<div class="cmp" role="img" aria-label="${esc(title)}. ${esc(rows.map((r) => `${r.name}: ${pct(r[key])}`).join('; '))}."><p class="ctitle">${esc(title)}</p>
${[...rows].sort((a, b) => b[key] - a[key]).map((r) => { const ci = r.ci?.[key]; return `<div class="crow${r.ours ? ' us' : ''}"><span class="name">${esc(r.name)}</span><span class="ctrack"><span class="hb ${r.ours ? 'k1' : 'k0'}" style="width:${(100 * r[key]).toFixed(1)}%"></span>${ci ? `<span class="ci" style="left:${(100 * ci[0]).toFixed(1)}%;width:${(100 * (ci[1] - ci[0])).toFixed(1)}%"></span>` : ''}</span><span class="val">${pct(r[key])}</span></div>`; }).join('\n')}
<div class="crow scale" aria-hidden="true"><span class="name"></span><span class="ctrack"><span>0</span><span>50</span><span>100 %</span></span><span class="val"></span></div></div>`;

// One whole in parts: [label, value, class].
const parts = (label, list, unit = '') => `<div class="parts" role="img" aria-label="${esc(label)}: ${esc(list.map(([l, v]) => `${l} ${v}${unit}`).join(', '))}.">${list.map(([, v, c]) => `<span class="${c}" style="flex:${v}"></span>`).join('')}</div>
<ul class="pkey">${list.map(([l, v, c]) => `<li><i class="${c}"></i>${esc(l)} <strong>${v}${unit}</strong></li>`).join('')}</ul>`;

const secs = (s) => (s < 1 ? `${s} s` : `${num(s)} s`);
const table = (head, rows, cls = '') => `<div class="scroll"><table${cls ? ` class="${cls}"` : ''}><thead><tr>${head.map((h) => `<th scope="col">${h}</th>`).join('')}</tr></thead><tbody>
${rows.map((r) => `<tr>${r.map((c, i) => `<td data-h="${esc(head[i].replace(/<span[^>]*>.*?<\/span>/g, '').replace(/<[^>]+>/g, '').trim())}">${c}</td>`).join('')}</tr>`).join('\n')}</tbody></table></div>`;
const more = (label, html) => `<details><summary>${label}</summary>${html}</details>`;

// ---- the page ------------------------------------------------------------------------------------
export function findingsPage(problems, th, data, shell) {
  const F = findings(), S = F.search, P = F.prove, V = F.speed, X = S.stats;
  const report = JSON.parse(read('lean/check-report.json'));
  const checked = problems.filter((p) => status(p).id === 'checked');
  const done = Object.fromEntries(data.theorems.map((t) => [t.id, t]));
  const by = (k) => checked.filter((p) => p.elsewhere.formal === k);
  const kinds = Object.keys(FORMAL).filter((k) => by(k).length);
  const all = X.all, sh = X.shared, a1 = all.search.first, a2 = all.search.both, pair = all.paired['first-both'];
  const both = a1.n10 - pair.top10.lost;
  const lines = checked.reduce((a, p) => a + (done[p.id]?.lines ?? 0), 0), lemmas = checked.reduce((a, p) => a + (done[p.id]?.lemmas ?? 0), 0);
  const missing = S.benchmark.shared.questions - sh.questions;

  const ours = [
    { name: 'UltraRanker, ours', ours: true, top10: sh.search.both.n10 / sh.questions, first: sh.search.both.n1 / sh.questions, ci: { top10: sh.search.both.top10.slice(1), first: sh.search.both.first.slice(1) } },
    { name: 'Our first search alone', ours: true, top10: sh.search.first.n10 / sh.questions, first: sh.search.first.n1 / sh.questions, ci: { top10: sh.search.first.top10.slice(1), first: sh.search.first.first.slice(1) } }];
  const cmp = [...S.others, ...ours];

  const row = (p) => { const r = F.references[p.id], d = done[p.id]; if (!r || !d) throw new Error(`${p.id}: needs a line under "references" in lean/findings.json`);
    return [`<a href="/p/${p.id}/"><strong>${esc(p.title)}</strong></a> ${badge(p.id)}`, `${esc(r[0])}. <a href="${esc(r[2])}">${esc(r[1])}</a>`,
      `${esc(p.elsewhere.text)}${r[3] ? ` <strong>${esc(r[3])}</strong>` : ''} <a href="/p/${p.id}/#elsewhere">References<span class="vh"> for ${esc(p.title)}</span></a>`,
      `${num(d.lines)} lines, ${d.lemmas} ${d.lemmas === 1 ? 'theorem' : 'lemmas and theorems'}. Kernel check ${day(p.check.checkedAt)}.`]; };

  // speed: before and after on a logarithmic axis from 0.1 s to 1,000 s
  const L0 = Math.log10(0.05), L1 = Math.log10(500), x = (s) => (100 * (Math.log10(s) - L0) / (L1 - L0)).toFixed(1);
  const blind = P.runs, armList = (keys) => keys.map((k, i) => [k, blind.arms[k], `k${i + 1}`]);
  const maxS = Math.max(...blind.rows.flatMap(([, , v]) => Object.values(v)));
  const blindChart = (title, keys) => { const arms = armList(keys), rows = blind.rows.filter(([, , v]) => keys.every((k) => v[k] !== undefined)), sum = (k) => rows.reduce((a, [, , v]) => a + v[k], 0);
    return `<div class="cmp" role="img" aria-label="${esc(title)}. ${esc(arms.map(([k, l]) => `${l}: ${sum(k)} seconds in all`).join('; '))}. The table below has every run."><p class="ctitle">${esc(title)}</p><p class="legend">${arms.map(([, l, c]) => `<span><i class="${c}"></i>${esc(l)}</span>`).join('')}</p>
${rows.map(([, n, v]) => arms.map(([k, , c], i) => `<div class="crow${i ? ' next' : ''}"><span class="name">${i ? '' : esc(n)}</span><span class="ctrack"><span class="hb ${c}" style="width:${(100 * v[k] / maxS).toFixed(1)}%"></span></span><span class="val">${v[k]} s</span></div>`).join('\n')).join('\n')}</div>`; };
  const A = V.agents;
  // The page has numbers of different ages, and says which is which. All the days come from the data.
  const checkedOn = day(report.checkedAt), searchedOn = days(checked.map((p) => p.elsewhere.searched).filter(Boolean));
  const measuredOn = days([S, P, V].flatMap((x) => x.measured));
  const failed = P.predictions.filter((p) => p.verdict === 'failed').length;

  const body = `<main id="main" class="wide find">
<header class="fhead"><p class="kicker">Findings</p><h1>What we found, and how it compares</h1>
<p class="lead">Two things are on this site: Lean proofs of ${checked.length} known theorems, and measurements of the tools that helped to write them. This page puts each beside what others have done, and says where we are behind.</p>
<p class="small">The numbers are not all of the same age. <strong>The theorems</strong> are counted again whenever this page is built, and the last full kernel check was on ${checkedOn}. We looked for the proofs of others on ${searchedOn}. <strong>Our tools</strong> were measured on ${measuredOn}, when there were fewer theorems. Those numbers are not updated. The published numbers of others were read on ${day(F.othersRead)}.</p></header>
${picture('findings', '(min-width:60rem) 40rem, 100vw') ? `<figure class="scene fpic">${picture('findings', '(min-width:60rem) 40rem, 100vw')}<figcaption>Two baskets: what others have, and what is ours. We keep them apart.</figcaption></figure>` : ''}
<div class="note"><p><strong>No new mathematics is claimed.</strong> Every theorem here was known. <strong>${unread(problems)}</strong> No Millennium problem is proved here. Each number of ours comes from a small number of runs on one computer.</p>
${legendOrigin()}</div>
<nav class="onpage" aria-label="On this page"><a href="#glance">At a glance</a><a href="#theorems">Theorems</a><a href="#search">Search</a><a href="#proving">Does it help to prove?</a><a href="#speed">Speed</a><a href="#limits">What this does not show</a><a href="#check">Check us</a></nav>

<section id="glance"><h2>At a glance</h2><div class="glance">
<div><p class="big">${checked.length}</p><p><strong>known theorems have a Lean proof here</strong> that the Lean kernel replayed. ${noneFound(problems)} ${origin('here')}</p><p><a href="#theorems">The table</a></p></div>
<div><p class="big">${a1.n10} → ${a2.n10}</p><p><strong>questions of ${all.questions} for which our search shows the right lemma</strong> in its first ten, since we added a second model. ${origin('measured')} The search may also say that it found nothing close enough, and then a right answer can stay hidden. If it must always show a list, it is ${all.search.first_raw.n10} → ${all.search.fused_raw.n10}. The best published system is well ahead. ${origin('known')}</p><p><a href="#search">The comparison</a></p></div>
<div><p class="big">238 → 234 s</p><p><strong>to prove four theorems, without and with that better search on offer.</strong> No agent used it, so this says nothing about its effect. ${origin('measured')}</p><p><a href="#proving">What failed</a></p></div>
<div><p class="big">${V.steps[2].before} → ${V.steps[2].after} s</p><p><strong>to replay the proofs in the kernel</strong> while we work. The slow check still decides what counts as proved. ${origin('measured')}</p><p><a href="#speed">Before and after</a></p></div>
</div></section>

<section id="theorems"><h2>The theorems</h2>
<p>${origin('known')} for the mathematics, ${origin('here')} for the Lean proof. <em>Lean</em> is a language in which a computer can check a proof. Its <em>kernel</em> is the small program that decides. <em>Mathlib</em> is Lean’s common library of mathematics, and our proofs build on it. Together they have ${num(lines)} lines and ${num(lemmas)} lemmas and theorems.</p>
<div class="cmp" role="img" aria-label="Lean proofs elsewhere: ${esc(kinds.map((k) => `${FORMAL[k]}: ${by(k).length}`).join('; '))}."><p class="ctitle">Is there a Lean proof elsewhere? ${checked.length} theorems</p>
${kinds.map((k) => `<div class="crow long"><span class="name">${esc(FORMAL[k])}</span><span class="ctrack"><span class="hb k1" style="width:${(100 * by(k).length / checked.length).toFixed(1)}%"></span></span><span class="val">${by(k).length}</span></div>`).join('\n')}</div>
<p class="small">We searched on ${searchedOn}. Then an AI agent of another make tried to refute the result, and found earlier proofs that we had missed. For proofs elsewhere we read the statement and looked for gaps in the source, but built none of them. Where we found no other proof, that does not mean that ours was the first. ${src('plan/prior-art.md', 'How we searched, and where we could not')}. A year in the table is that of the theorem. The reference beside it is a page for a general reader, most often on Wikipedia, that we opened, and not always the original paper.</p>
${reviewCall(problems)}
${kinds.map((k) => `<h3>${esc(FORMAL[k])} <span class="count">${by(k).length}</span></h3>
${table(['Theorem', 'The known result', 'In Lean elsewhere', 'Our proof'], by(k).map(row), 'theorems')}`).join('\n')}
<p class="small">Lines count our proof files with their comments, without the statement, the definitions and Mathlib. A short proof can lean on a large library: the length says little about the difficulty.</p></section>

<section id="search"><h2>Search: finding a lemma by its meaning</h2>
<p>Mathlib is too large to know by heart: our index has ${num(S.index.statements)} of its statements. ${origin('measured')} Someone writing a proof often knows what a lemma says and not what it is called. So we built a search that takes a sentence. It runs on our own computer. We call it the <em>UltraRanker</em>, though it is a simple thing: two models by others, each turning a sentence into numbers so that sentences with a like meaning lie close together. One is Qwen3-Embedding-4B, a general model. The other is ${src('https://huggingface.co/delta-lab-ai/lean-finder', 'Lean Finder')}, made for Mathlib. The two lists are merged by rank.</p>
<figure class="example"><figcaption>One real question of the benchmark, asked on ${day(S.example.asked)}</figcaption>
<blockquote>“${esc(S.example.question)}”</blockquote>
<div class="two"><div><p><strong>First search alone</strong> shows only these:</p><ol>${S.example.before.map((n) => `<li><code>${esc(n)}</code></li>`).join('')}</ol></div>
<div><p><strong>UltraRanker</strong>, the first five:</p><ol>${S.example.after.map((n) => `<li>${n === S.example.answer ? `<mark><code>${esc(n)}</code></mark> the right answer` : `<code>${esc(n)}</code>`}</li>`).join('')}</ol></div></div>
<p class="small">Chosen because it shows the difference well, not at random. There are ${pair.top10.lost} questions where the UltraRanker loses the right answer that the first search had.</p></figure>

<h3>The test</h3>
<p>${origin('known')} MathlibQR is a public benchmark by the authors of LeanSearch v2 (${src(S.benchmark.source, S.benchmark.where)}): ${S.benchmark.questions} questions about ${S.benchmark.declarations} declarations of Mathlib, written in up to six styles. Exactly one answer counts as right. ${all.questions} of the questions, about ${all.declarations} declarations, can be asked here. The answers to the others are not in our index under that name.</p>
<h3>Before and after, on the same ${all.questions} questions ${origin('measured')}</h3>
<div class="cmp"><p class="ctitle">Is the right lemma in the first ten?</p>
${parts('Right lemma in the first ten', [['With both searches', both, 'k1'], ['Only with the UltraRanker', pair.top10.gained, 'k3'], ['Only with the first search', pair.top10.lost, 'k2'], ['With neither', all.questions - both - pair.top10.gained - pair.top10.lost, 'rest']])}</div>
${table(['', 'First search', 'UltraRanker', 'Difference, 95 % interval', 'Paired test'], [
    ['Right lemma in the first ten', `${a1.n10} (${pct(a1.n10 / all.questions)})`, `<strong>${a2.n10}</strong> (${pct(a2.n10 / all.questions)})`, `${pts(pair.top10.difference[0])} points (${pts(pair.top10.difference[1])} to ${pts(pair.top10.difference[2])})`, 'p < 0.001'],
    ['Right lemma in first place', `${a1.n1} (${pct(a1.n1 / all.questions)})`, `<strong>${a2.n1}</strong> (${pct(a2.n1 / all.questions)})`, `${pts(pair.first.difference[0])} points (${pts(pair.first.difference[1])} to ${pts(pair.first.difference[2])})`, 'p < 0.001'],
    ['Refused, though an answer exists', a1.refused, `<strong>${a2.refused}</strong>`, '', ''],
    ['Time for a new question (median)', `${S.seconds.first} s`, `${S.seconds.both} s`, '', '']])}
<p class="small">The questions come in groups about one declaration, so they are not independent. The intervals therefore draw whole declarations (10,000 bootstrap draws). The paired test is McNemar’s exact test on questions. A second test that swaps whole declarations agrees. The ranks of all ${all.questions} questions are in ${src(X.source)}, and ${src(X.script)} computes every number of this table.</p>
<p><strong>Why the true gain is probably smaller.</strong> The rule that merges the two lists was chosen among eight on these same questions. Part of the gain comes from fewer refusals: the search refuses to answer when nothing is close enough. Without that rule, the first ten hold the right lemma for ${all.search.first_raw.n10} questions before and ${all.search.fused_raw.n10} after, a gain of ${(100 * all.paired['first_raw-fused_raw'].top10.difference[0]).toFixed(1)} points and not ${(100 * pair.top10.difference[0]).toFixed(1)}. And Lean Finder may have met some of these theorems in its training.</p>

<h3>Beside the published numbers</h3>
<p>The authors compare systems on ${S.benchmark.shared.questions} of the questions, those whose answer every system has. We can ask ${sh.questions} of these. <strong>We are behind the best.</strong> Lean Finder V2 finds the right lemma in its first ten for ${pct(S.others[0].top10)} of the questions, and we do for ${pct(ours[0].top10)}. LeanSearch v2 with its second sorting is ahead too. Ours runs on one computer of our own. Others may do that too.</p>
<div class="pairc">${recallChart('Right lemma in the first ten', cmp, 'top10')}${recallChart('Right lemma in first place', cmp, 'first')}</div>
<p class="legend"><span><i class="k1"></i>${origin('measured')}, on ${sh.questions} questions, with the 95 % interval as a thin line</span><span><i class="k0"></i>${origin('known')}, on ${S.benchmark.shared.questions} questions</span></p>
${more('The same numbers as a table, with their sources', table(['System', 'First ten', 'First place', 'Source', 'About it'], [...cmp].sort((p, q) => q.top10 - p.top10).map((r) => [r.ours ? `<strong>${esc(r.name)}</strong>` : esc(r.name), pct(r.top10), pct(r.first), r.ours ? `${origin('measured')} ${src(X.source, 'our ranks')}` : src(r.source, `arXiv ${r.source.match(/\d{4}\.\d{5}/)[0]}, ${r.where}`), r.ours ? `Interval for the first ten: ${pct(r.ci.top10[0])} to ${pct(r.ci.top10[1])}.` : esc(r.note)])))}
<div class="note"><p><strong>Read this chart with care.</strong></p><ul>
<li>We could not ask ${missing} of the ${S.benchmark.shared.questions} questions. If all ${missing} count as failures, we have ${pct(sh.search.both.n10 / S.benchmark.shared.questions)} and not ${pct(ours[0].top10)}.</li>
<li>The systems search different versions of Mathlib: ours v4.37.1, LeanSearch v2 v4.28.0-rc1. A newer library has more lemmas to confuse, and new names.</li>
<li>Our search may refuse to answer, and a refusal counts as a failure. We do not know of such a rule in the others. Without it we have ${pct(sh.search.fused_raw.n10 / sh.questions)}.</li>
<li>The authors of Lean Finder V2 measured their own system, as we did ours. The numbers of the others in its table are theirs or repeated.</li>
<li>The Lean Finder that we use is the public file of June 2026. Its authors say that it is stronger than the model of their first paper. We do not know whether it is one of the versions in the paper on V2.</li>
<li>“First place” is what the papers call nDCG@1. With one right answer per question, the two are the same.</li></ul></div>
<h3>Numbers that cannot be compared with ours</h3>
<p>These come from other tests. They are here so that nobody puts them beside the chart above.</p>
${table(['System and test', 'Result', 'What was measured', 'Why it is not comparable'], S.elsewhere.map((e) => [`${esc(e.name)}. ${src(e.source, e.where)}`, `<strong>${esc(e.value)}</strong>`, esc(e.metric), esc(e.differs)]))}</section>

<section id="proving"><h2>Does it help to prove?</h2>
<p class="lead"><strong>Not that we can show.</strong> It is shown that the better search finds more lemmas. It is not shown that anyone proves faster with it.</p>
<p>An <em>agent</em> is a language model that works by itself with tools. We gave agents only the statement of a theorem that we had already proved, and let them prove it again without our proof. Lean accepted all 14 proofs of these blind runs. We did not replay them with <code>leanchecker</code>. We had written down what we expected of four changes. All ${word(failed)} expectations failed.</p>
${table(['What we tried', 'What we expected', `What happened ${origin('measured')}`, 'Result'], P.predictions.map((p) => [`<strong>${esc(p.idea)}</strong>`, esc(upper(p.predicted)), `${esc(p.got)} <span class="small">${src(p.source, 'Source')}</span>`, `<span class="verdict v-${p.verdict.replace(' ', '-')}">${esc(upper(p.verdict))}</span>`]), 'preds')}
<div class="pairc">${blindChart('Better search offered: seconds per theorem', ['one', 'ultra'])}${blindChart('Told to search first: seconds per theorem', ['checker', 'first'])}</div>
<p class="small">One run for each bar. In four pairs of runs that differed only in a tool nobody used, the times differed by 5 to 17 %. That is too few to say how large chance differences can be. So no bar here is longer than its neighbour beyond doubt.</p>
${more('The same numbers as a table', table(['Theorem', ...Object.values(blind.arms).map(esc)], blind.rows.map(([id, n, v]) => [`<a href="/p/${id}/">${esc(n)}</a>`, ...Object.keys(blind.arms).map((k) => (v[k] === undefined ? 'not run' : `${v[k]} s`))])))}
<h3>Why search did not matter here</h3>
<div class="cmp"><p class="ctitle">Where the time went in the first ${P.writer.runs} runs, ${P.writer.seconds} s in all</p>
${parts('Share of the time', P.writer.parts.map(([l, v], i) => [l, v, `k${i + 1}`]), ' %')}</div>
<p>${origin('measured')} Asking the search took so little time that it rounds to 0 %. The agents knew most lemmas by name, probably because the theorems are in textbooks, and looked up details with a plain text search. The model writes about ${P.writer.tokensPerSecond} tokens a second whatever it does (a token is a word or a piece of one), so the time is the length of the proof. On mathematics that nobody has written down this may be different. We have not tested it.</p>
<h3>What others report ${origin('known')}</h3>
<p>Two papers let an agent prove harder problems, with and without search. There, weak search can hurt and good search can help. We saw no help, on theorems that are easier. Their model, their problems and their budget are different, so the numbers cannot be put beside ours.</p>
${table(['Agent', 'No search tool', 'With some search tools', 'With the best one', 'Source'], S.withProvers.map((w) => [esc(w.system), esc(w.none), esc(w.weak), `<strong>${esc(w.strong)}</strong>`, src(w.source, `arXiv ${w.source.match(/\d{4}\.\d{5}/)[0]}, ${w.where}`)]))}</section>

<section id="speed"><h2>Speed: checking in two steps</h2>
<p>${origin('measured')} Lean was slow for a dull reason: each check loaded Mathlib again. Now one Lean stays loaded while an agent writes. Then comes a fast replay of the whole proof in the kernel, good enough to build on. The slow replay with Lean’s own <code>leanchecker</code>, a separate program that uses the same kernel, comes last, and <strong>only it may call a theorem proved</strong>.</p>
<div class="cmp dumb" role="img" aria-label="Seconds before and after. ${esc(V.steps.map((s) => `${s.name}: ${s.before} to ${s.after} seconds`).join('; '))}."><p class="ctitle">Seconds, before and after. Each line on the scale is ten times the one before.</p><p class="legend"><span><i class="k0 dot"></i>Before</span><span><i class="k1 dot"></i>After</span></p>
${V.steps.map((s) => `<div class="crow"><span class="name">${esc(s.name)}</span><span class="ctrack">${[0.1, 1, 10, 100].map((g) => `<i class="gl" style="left:${x(g)}%"></i>`).join('')}<i class="bridge" style="left:${x(s.after)}%;width:${(x(s.before) - x(s.after)).toFixed(1)}%"></i><i class="pt k0" style="left:${x(s.before)}%"></i><i class="pt k1" style="left:${x(s.after)}%"></i></span><span class="val">${s.before} → ${s.after}</span></div>`).join('\n')}
<div class="crow scale" aria-hidden="true"><span class="name"></span><span class="ctrack">${[0.1, 1, 10, 100].map((g) => `<span style="left:${x(g)}%">${g} s</span>`).join('')}</span><span class="val"></span></div></div>
${more('The same numbers as a table', table(['Step', 'Before', 'After', 'What changed'], V.steps.map((s) => [esc(s.name), secs(s.before), secs(s.after), esc(s.how)])))}
<p>The full check has not become fast: ${V.full.seconds} s for ${V.full.proofs} proofs, and about ${V.full.minutesNow} minutes with the false proofs that it must refuse. We measured this on ${days(V.measured)}. Now there are ${checked.length} proofs, and we have not put a newer time here. The two replays were compared on ${V.compared.verdicts} verdicts and never disagreed. That is an alarm bell, not a proof. ${src(V.source, 'How it was measured')}.</p>
<h3>Several agents at once</h3>
${table(['Run', 'Time', 'Tokens'], [
    ['A zero-free region of zeta, four parts: one agent', `${A.one.seconds} s`, num(A.one.tokens)],
    ['The same four parts: four agents, one part each', `<strong>${A.four.seconds} s</strong>`, num(A.four.tokens)],
    ['De la Vallée-Poussin’s region: three agents', `<strong>${A.three.seconds} s</strong>, for ${A.three.work} s of work together`, 'not recorded']])}
<p>${origin('measured')} Four agents were ${(A.one.seconds / A.four.seconds).toFixed(1)} times as fast for ${(A.four.tokens / A.one.tokens).toFixed(1)} times the tokens. This is one trial of one easy theorem. The time to split the proof into parts is in neither number.</p></section>

<section id="limits"><h2>What this does not show</h2><ul class="limits">
<li><strong>Nothing new in mathematics.</strong> All ${checked.length} theorems were known, many of them for a century or more.</li>
<li><strong>Not that the statements are right.</strong> ${unread(problems)} An error there would leave a correct proof of the wrong theorem. <a href="${reviewHref}">You can help</a>.</li>
<li><strong>Not that ours came first.</strong> Most of these theorems already had a Lean proof elsewhere, or a stronger one.</li>
<li><strong>Not that agents can do new mathematics.</strong> These theorems are in books, and the model has very likely read proofs of them. We cannot separate memory from reasoning.</li>
<li><strong>Single runs.</strong> Most times on this page are one run. In four pairs of runs that differed only in a tool nobody used, the times differed by 5 to 17 %. That is too few to say how large chance differences can be. We show intervals only for the search, where we have the answer to every question.</li>
<li><strong>One computer, one family of models.</strong> Everything was measured on one workstation, and the proofs were written with Claude models. Others may see other numbers.</li>
<li><strong>We tested ourselves.</strong> The people and agents who built the search also measured it, and chose its settings on the test questions.</li>
<li><strong>No independent checker.</strong> Both replays use Lean’s own kernel. No checker written by others has been run on these proofs.</li>
<li><strong>Trust in Lean remains.</strong> The proofs depend on Lean’s kernel, on Mathlib’s definitions, and on our definitions where a statement uses them.</li></ul></section>

<section id="check"><h2>How to check us</h2>
<p>You need Lean’s <code>elan</code>, Lua and <code>jq</code>. The first command downloads several gigabytes of compiled Mathlib.</p>
<pre class="plain"><code>git clone ${REPO}
cd lean/lean &amp;&amp; lake exe cache get &amp;&amp; cd ..
lua scripts/check_proofs.lua            # the full check of every proof
lua scripts/check_proofs.lua --cheats   # false proofs that it must refuse
lua ${X.script}      # the search numbers of this page</code></pre>
<dl class="facts"><div><dt>Lean</dt><dd>${esc(report.toolchain.split(':').pop())}</dd></div><div><dt>Mathlib</dt><dd><code>${esc(report.mathlibRev.slice(0, 10))}</code></dd></div><div><dt>Last full check</dt><dd>${day(report.checkedAt)}</dd></div><div><dt>Commit of that check</dt><dd><a href="${REPO}/commit/${data.checkCommit}"><code>${data.checkCommit.slice(0, 7)}</code></a></dd></div>
<div><dt>Axioms</dt><dd>${esc([...new Set(checked.flatMap((p) => p.check.axioms ?? []))].join(', '))}: the three standard ones of Lean, and no others</dd></div></dl>
<p>The check compares each statement with a locked copy, looks for gaps and further axioms, and replays every proof in the kernel. <a href="/progress/">The progress page</a> shows when each proof was finished, and by whom. The plans and all measurements are in <a href="${REPO}/tree/main/plan">the repository</a>. If you find an error, <a href="${reviewHref}">tell us</a>.</p></section>
</main><footer class="wide"><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>. Every number on this page is in ${src('lean/findings.json')} or is counted from the repository.</p></footer>`;
  return shell({ title: 'What we found, and how it compares · Lean progress board', description: `Lean proofs of ${checked.length} known theorems, and a search for lemmas, beside the work of others: what is shown, what failed, and what nobody has reviewed yet.`, current: '/findings/', assets: ['/findings.css'], body });
}
