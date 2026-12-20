// The pages that are not one problem's page: home, CentiLEAN, the Millennium pages, the plain list, 404.
// All wording is here or in lean/*.json; nothing is invented per build.
import { scene } from './characters.mjs';
import { esc, shell, status, accentStyle, motif, menuGroups, REPO } from './site-lib.mjs';

const paras = (list) => list.map((t) => `<p>${t}</p>`).join('\n');
const ul = (list) => `<ul>${list.map((t) => `<li>${t}</li>`).join('')}</ul>`;
const num = (n) => n.toLocaleString('en-US');
const DATE = '20 December 2026';
const short = (p) => p.title.replace(/ \(.*$/, '');

function card(href, title, text, t, st) {
  return `<article class="card themed" style="${accentStyle(t)}"><div class="motif">${motif(t)}</div>
<h3><a class="stretch" href="${href}">${esc(title)}</a></h3>
<p class="chip s-${st.id}">${esc(st.label)}</p><p>${esc(text)}</p></article>`;
}

// ---------------------------------------------------------------------------------------------
export function landing(problems, th, prog) {
  const withStatus = problems.map((p) => ({ p, st: status(p) }));
  const names = (id) => withStatus.filter((x) => x.st.id === id).map((x) => esc(short(x.p)));
  const list = (a) => (a.length ? a.join('; ') : 'none');
  const checked = names('checked'), progress = names('progress'), fresh = names('new');
  const groups = menuGroups().filter((g) => g.id !== 'millennium');
  const cards = (g) => problems.filter((p) => th.problems[p.id].group === g.id)
    .map((p) => card(`/p/${p.id}/`, p.title, th.problems[p.id].card, th.problems[p.id], status(p))).join('\n');
  const mill = prog.problems.map((m) => card(`/millennium/${m.id}/`, m.title, m.card, th.problems[m.id], { id: 'millennium', label: 'Not proved here' })).join('\n');
  const body = `<main id="main" class="wide">
<section class="intro"><h1>Hard mathematics, proved in the open, one checked step at a time</h1>
${scene('hello')}
${paras([
    'Tillandsias is a platform where many small AI agents work together: some in the cloud, some on one ordinary workstation. Here we point it at mathematics. The agents plan and prove, and Lean, a proof checker, decides what counts.',
    'We aim high: at all seven Millennium problems. Where others already have a proof or a claim, we want to check it, extend it and explain it. Our furthest target is a second, independent Lean proof of two Navier–Stokes cases. We start small, with known results, so that every part of the method can be tested.',
    'We publish the way each proof was found as well as the proof: the plan, the dead ends, the cost, and points where anyone can pick up the work. If the method helps us, it should help other researchers too.'])}
</section>
<section><h2>How it works</h2>
<ol class="how">
<li><strong>Lock the statement.</strong> We copy a problem from a trusted source into Lean and record its hash, so nobody can quietly change what is being proved.</li>
<li><strong>Plan.</strong> A large model splits the proof into lemmas. It shows that the theorem follows from them while they are still gaps, marked <code>sorry</code>.</li>
<li><strong>Prove.</strong> Smaller models each take one lemma and try to close it. Lean compiles every attempt.</li>
<li><strong>Check.</strong> A script asks the Lean kernel to replay the proof. Only then does a page say that a problem is checked here.</li>
<li><strong>Record.</strong> Every step is kept, so you can walk back from the result to the start, open any snapshot, and continue from it.</li>
</ol>
<p>Tillandsias gives each project its own safe workspace, with the agents, the tools and a queue for heavy jobs. Splitting the work into small, focused jobs is the idea we are testing: each agent needs little context, and a weak one can waste time but cannot get a false proof accepted.</p></section>
<section class="two"><div><h2>What works today</h2>
${ul([
    `Checked by the Lean kernel here: ${list(checked)}.`,
    `In progress, with the statement in Lean and the proof not finished: ${list(progress)}.`,
    fresh.length ? `Not started: ${list(fresh)}.` : '',
    'One agent can plan and prove a theorem alone, and a planner can share the lemmas out to smaller provers. Every run is recorded.'].filter(Boolean))}
</div><div><h2>Not yet</h2>
${ul([
    'Local models and Local Experts, small tools on the same computer that look things up for the agents, have not yet contributed to a proof.',
    'We have not shown that a team of agents is faster or cheaper than one agent. The runs so far are of different problems, so they cannot be compared. A fair test is planned.',
    'No page shows a chance of success. <a href="/centilean/">CentiLEAN</a> explains why.',
    'We have proved none of the Millennium problems.'])}
</div></section>
<section><h2>The problems</h2>
${groups.map((g) => `<h3 class="grouphead">${esc(g.title)}</h3><p class="small">${esc(g.blurb)}</p><div class="cards">${cards(g)}</div>`).join('\n')}
<h3 class="grouphead">Millennium problems</h3><p class="small">${esc(th.groups.find((g) => g.id === 'millennium').blurb)} Each page reports what others have claimed, as of ${DATE}.</p>
<div class="cards">${mill}</div></section>
<section><h2>How we measure progress</h2>
<p>A proof search does not end with one number that means “nearly there”. <a href="/centilean/">CentiLEAN</a> is our proposal for what to track instead. It is a proposal under review.</p></section>
</main><footer class="wide"><p><a href="${REPO}">Source and history</a>. <a href="/board/">Live board</a> (an interactive view that needs JavaScript).</p></footer>`;
  return shell({ title: 'Lean progress board', description: 'Hard mathematics proved in the open with small cooperating agents: what Lean has checked here, and how each proof came about.', current: '/', body });
}

// ---------------------------------------------------------------------------------------------
export function millennium(m, t, prog) {
  const body = `<main id="main">
<div class="hero"><div class="motif">${motif(t)}</div><div>
<p class="kicker">Millennium problems · <span class="chip s-millennium">Not proved here</span></p>
<h1>${esc(m.title)}</h1></div></div>
<p class="note"><strong>We have proved none of the Millennium problems.</strong> This page reports what others have proved or claimed, as our research notes recorded it on ${DATE}. This field moves fast. The page has no check marks, because nothing here was checked by us.</p>
<h2 id="question">The question</h2><p class="lead">${esc(m.question)}</p>
<h2 id="claimed">What others have proved or claimed</h2>${ul(m.claimed.map(esc))}
<h2 id="accepted">What is accepted</h2><p>${esc(m.accepted)}</p>
<p class="small">${esc(prog.clayRules)}</p>
<h2 id="lean">The statement in Lean</h2><p>${esc(m.lean)}</p>
<h2 id="plan">What we plan to contribute</h2>${m.plan.map((x) => `<p>${esc(x)}</p>`).join('\n')}
<p class="small">A plan is not a result. Outward steps, such as pull requests or announcements, wait for the project owner.</p>
<h2 id="sources">Sources</h2>
<p class="small">All read on ${DATE}, through our research notes. Some were seen only in search summaries, which our notes say are leads and not evidence.</p>
<ul>${m.sources.map(([title, url]) => `<li><a href="${esc(url)}">${esc(title)}</a></li>`).join('')}</ul>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: `${m.title} · Lean progress board`, description: `${m.card} We have proved none of the Millennium problems. This page reports what others have claimed as of ${DATE}.`, current: `/millennium/${m.id}/`, themed: true, style: accentStyle(t), body });
}

// ---------------------------------------------------------------------------------------------
export function fallback() {
  const groups = menuGroups();
  const body = `<main id="main"><h1>All problems</h1>
<p class="lead">The list lives in the menu at the top left of every page, and as cards on the <a href="/">home page</a>. This page is a plain copy. It works without JavaScript.</p>
${groups.map((g) => `<h2>${esc(g.title)}</h2><ul>${g.items.map(([h, t]) => `<li><a href="${h}">${esc(t)}</a></li>`).join('')}</ul>`).join('\n')}
</main>`;
  return shell({ title: 'All problems · Lean progress board', description: 'A plain list of every problem on the Lean progress board.', current: '/problems/', body });
}

export function notFound() {
  return shell({ title: 'Page not found · Lean progress board', description: 'This page does not exist.', body: `<main id="main"><h1>Page not found</h1>
${scene('lost')}
<p>There is nothing at this address. Try the menu at the top left, or go to the <a href="/">home page</a>.</p></main>` });
}

// ---------------------------------------------------------------------------------------------
export function centilean() {
  const rows = [
    ['The statement was locked', '08:42:37', 'no plan yet', '1', '1', 'not counted'],
    ['The plan was made', '08:44:28', '0 of 5', '5', '1', num(55806)],
    ['Lemmas 3 and 4 were closed', '08:45:25', '2 of 5', '3', '1', num(139273)],
    ['Lemmas 2 and 5 were closed', '08:45:26', '4 of 5', '1', '1', num(221777)],
    ['Lemma 1 was closed', '08:45:37', '5 of 5', '0', 'none left', num(265403)],
    ['The checker accepted the proof', '08:46:45 and 08:47:43', '5 of 5', '0', 'none left', num(265403)],
  ];
  const body = `<main id="main">
<div class="hero"><div class="motif">${motif({ motif: 'choice-tree', caption: 'A tree of choices. Each plan is a choice, and each plan needs all of its lemmas.' })}</div><div>
<p class="kicker">How we measure progress</p><h1>CentiLEAN</h1></div></div>
<p class="note"><strong>This is a proposal under review.</strong> An independent review on 20 December 2026 confirmed the proved rules and found <a href="#review">real gaps</a>, which are being fixed. Nothing here is final, and most of it is not yet built. The numbers in the worked example are real.</p>
<p class="lead">When a person or a team of agents works on a proof, “how far along are we?” has no simple answer. CentiLEAN is our attempt to say what we know, what we guess, and which is which.</p>
<nav class="onpage" aria-label="On this page"><a href="#idea">The idea</a><a href="#game">Not a game</a><a href="#state">What we track</a><a href="#chance">No chance yet</a><a href="#blunder">Blunders</a><a href="#proved">What is proved</a><a href="#review">What a review found</a><a href="#example">Worked example</a><a href="#resume">Resume</a></nav>

<h2 id="idea">Where the idea came from</h2>
${paras([
    'Chess engines such as Stockfish report a score in centipawns. A centipawn began as a hundredth of a pawn. Since the engine’s evaluation became a neural network, that stopped working: the score needed for an even chance of winning drifted from 113 in June 2020 to 167 in July 2022.',
    'Stockfish 15.1 fixed the meaning. Now 100 centipawns means that the engine has an even chance of winning from that position, in games of the engine against itself at a set speed. The scale was fitted to about 340 million positions taken from 5.6 million games.',
    'Three lessons carry over. A unit named after one thing can lose its meaning, so it must be tied to outcomes. The tie drifts when the evaluator changes, so it must be refitted. And the number describes one player, one opponent and one setting, not the position itself.'])}

<h2 id="game">A proof search is not quite a two-player game</h2>
${paras([
    'A proof can be drawn as a tree. A goal can be reached by several plans, and one working plan is enough. A plan needs all of its lemmas, and one false lemma ends it. In the jargon, goals are “or” nodes and plans are “and” nodes. Chess is the special case where “and” means “the worst of them”.',
    'But nobody chooses the worst lemma against us. A lemma was true or false before we looked. So a number here is a measure of our own ignorance, not a score against an opponent. Also, two plans can share a lemma, and then one failure sinks both. A chess move never works like that.'])}

<h2 id="state">What we track</h2>
<p>CentiLEAN is a set of five things, not one number. The first three are facts. The last two are estimates, and are kept apart.</p>
<div class="scroll"><table><thead><tr><th>What</th><th>Kind</th><th>In plain words</th></tr></thead><tbody>
<tr><td><strong>Work finished</strong></td><td>Fact</td><td>Which lemmas Lean has closed. Closing a lemma never lowers this.</td></tr>
<tr><td><strong>Where we stand</strong></td><td>Fact</td><td>Open, proved or refuted. Once decided, it stays decided.</td></tr>
<tr><td><strong>How far to go, and what would sink it</strong></td><td>Fact, given the plan</td><td>The fewest open lemmas that would finish the job, and the fewest false lemmas that would end it. “One false lemma would end this plan” is a sentence we expect to print often.</td></tr>
<tr><td><strong>The chance</strong></td><td>Estimate</td><td>The share of comparable runs that end checked within their budget. It is an interval, not a point.</td></tr>
<tr><td><strong>The evidence</strong></td><td>Count</td><td>How many earlier forecasts of the same kind have been settled, and how many attacks a lemma has survived.</td></tr>
</tbody></table></div>
<p class="small">A progress number is never a chance of success. A plan can be wrong, and the work finished says nothing about how much remains.</p>

<h2 id="chance">Why no chance of success is shown yet</h2>
${paras([
    'We have defined a score on the Stockfish pattern, called cL, where 100 cL would mean that half of comparable runs end checked. We hold it back. Stockfish’s scale was fitted to millions of games. We have only a few runs, each of a different kind.',
    'Our rule is that a chance may be shown for a kind of problem only when at least 30 forecasts of that kind have come true or failed, at least one of them was a refuted lemma, and the forecasts beat simply quoting the average. Thirty is a proposal. Today, no kind passes. Until then a page shows counts, such as “5 lemmas closed, none refuted, in 1 run”.',
    'A forecast is written down before its outcome. One edited afterwards is void.'])}

${scene('fog')}
<h2 id="blunder">What a blunder is</h2>
${paras([
    'A blunder is a lemma that Lean shows to be false, by a proof of its opposite or by a counterexample that the kernel or <code>decide</code> confirms. An opinion that a lemma “looks false” does not count.',
    'A blunder ends its plan. The lemmas already closed stay true and stay in the record, but they no longer count towards the theorem. This is why “four of five lemmas closed” can be worth nothing: if the fifth is false, the work still standing is zero.',
    'To catch blunders early, the plan is to attack each open lemma before a prover is paid for it: try its opposite with cheap tools first. Surviving an attack never lowers the chance that a lemma is true, but how much it raises it depends on how many false lemmas that attack would have caught. The first measurement is below: simple attacks miss many false lemmas. So survived attacks are shown as a count and move no number.'])}

<h2 id="proved">What is proved, and what cannot be</h2>
<p>The rules of CentiLEAN are modelled in Lean, in a file of about 900 lines. Our design note records that it compiled with 29 theorems and no new axioms when it was written. In plain words, it proves that:</p>
${ul([
    'a better part never gives a worse whole;',
    'a false lemma refutes its plan, and a proved plan proves its goal;',
    'once a goal is decided, no later step undoes it;',
    '“fewest lemmas left” and “fewest false lemmas that would sink it” are the true minimums, as long as no lemma is shared;',
    'work finished is never lowered by a search step;',
    'a chance interval, computed by the stated rules, is correct whatever way the lemmas depend on each other;',
    'the Brier score, which we use to judge forecasts, rewards honest chances.'])}
<p>It also shows by example that some tempting rules fail. Multiplying lemma chances is wrong: two lemmas at one half could give a plan chance of zero, one half or one quarter, depending on how they depend on each other. Counting shared lemmas twice is wrong. And “nearly done” can mean nothing, as above.</p>
<p><strong>What no proof can give:</strong> that an estimate is right. Every theorem about chances starts from the assumption that the inputs are correct. Only outcomes can test that, and that is the point of recording forecasts. Likewise nothing proves that a weight reflects difficulty, that an attack has power, or that nobody missed a better plan.</p>

<h2 id="review">What an independent review found</h2>
<p>A second agent, which had no part in the design, tried to break it. The proved rules held. These gaps did not:</p>
${ul([
    'The state did not record the effort spent or the blunders so far, and both matter when deciding whether to go on.',
    'The rule for choosing the next lemma had no memory. It could pick the same failed lemma for ever.',
    '“Fewest lemmas left” is useful for choosing work, but it does not measure progress. It can rise when a plan gets better.',
    'A refuted plan was treated as the end of the goal, when it only means that a new plan is needed.'])}
<p>The review also tested the attacks on 36 false lemmas, written to look like honest mistakes, and 14 true ones:</p>
<div class="scroll"><table><thead><tr><th>Attack</th><th>False lemmas caught, of 36</th></tr></thead><tbody>
<tr><td>Simple Lean tactics on the opposite statement</td><td>0</td></tr>
<tr><td>Random testing with Lean’s <code>plausible</code></td><td>3</td></tr>
<tr><td>A search through small numbers</td><td>26 suspected, 15 confirmed by a cheap check</td></tr>
</tbody></table></div>
<p>No true lemma was accused. The false lemmas were chosen to be quick to settle, so the real success rate is probably lower.</p>

<h2 id="example">A worked example: Erdős 1084</h2>
<p>This was our first finished run, for <a href="/p/erdos-1084-easy-upper-d2/">Erdős 1084</a>. A planner and five smaller provers closed five lemmas. We replay it as CentiLEAN would have shown it. We assumed that one plan was in the tree, that each open lemma counts as one, and that the glue between lemmas counts as closed because the skeleton compiled.</p>
<div class="scroll"><table><thead><tr><th>Step</th><th>Time (UTC)</th><th>Lemmas closed</th><th>Left to prove</th><th>False lemmas that would end it</th><th>Tokens so far</th></tr></thead><tbody>
${rows.map((r) => `<tr>${r.map((c) => `<td>${esc(c)}</td>`).join('')}</tr>`).join('\n')}
</tbody></table></div>
${ul([
    'From the first second until the last lemma, one false lemma would have lost the run, and no second plan existed in Lean. At 08:45:26 the state was “four of five”, which looks close and could have been worth nothing.',
    'No attack on any lemma was recorded. The run was safe in hindsight, not by evidence.',
    'The chance column is empty on purpose. With lemma chances anywhere from one half to one, the honest interval for the plan is zero to one: it says nothing. So none is shown.',
    'In hindsight the lemmas needed 8 compile attempts in all (2, 1, 3, 1, 1). Counted by attempts, the work left would have read 8, 4, 2, 0. That is a measurement afterwards, not a forecast.',
    'This was one easy theorem, and a proof of a stronger bound is known. The agents were told not to look for one, and may have seen one in training. This example cannot tell a good forecaster from an overconfident one.'])}

<h2 id="resume">How partial progress is resumed</h2>
${paras([
    'A snapshot is a git commit, pushed, in which the proof file compiles with its gaps marked <code>sorry</code> and still states the locked theorem. Nothing larger is stored. The goals, the tree of lemmas and Lean’s state are worked out again from the files, which takes about a quarter of a minute.',
    'Snapshots are taken when a run starts, when the plan first compiles, when a lemma closes, before anything is thrown away, and when a run stops. Each problem page links to them under “Open the proof as it was here”. The plan of the Erdős 1084 run is a real example:'])}
<pre class="plain"><code>git clone ${REPO} &amp;&amp; cd lean
git switch -c my-attempt 26d9b95
cd lean &amp;&amp; lake exe cache get &amp;&amp; lake build
cd .. &amp;&amp; lua scripts/check_proofs.lua</code></pre>
${paras([
    'The first command fetches the project and the second starts your own branch at the snapshot. The third downloads prebuilt Mathlib and builds, and the last asks the checker which proofs the kernel accepts. The lemmas that still say <code>sorry</code> are what is left to do.',
    'Branches that hold snapshots are merged, never squashed or rebased, because that would destroy the snapshots. Before anything from a run is staged, <code>lua scripts/journal.lua lint</code> must pass: it refuses private data.',
    'A script that computes the state above from a snapshot is planned. It does not exist yet.'])}
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: 'CentiLEAN · Lean progress board', description: 'A proposal for measuring progress on a proof: what is finished, where we stand, how far to go, and why no chance of success is shown yet. Under review.', current: '/centilean/', themed: true, style: accentStyle({ accent: '#455a64', accentDark: '#b0c4ce' }), body });
}
