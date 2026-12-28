// The pages that are not one problem's page: home, CentiLEAN, the Millennium pages, the plain list, 404.
// All wording is here or in lean/*.json; nothing is invented per build.
import { scene } from './characters.mjs';
import { centileanTop, centileanAround } from './site-measures.mjs';
import { esc, shell, status, accentStyle, motif, picture, hero, drawing, menuGroups, groupCount, groupItem, stepPictures, origin, get, REPO, ELSEWHERE } from './site-lib.mjs';
import { day, findings, legendOrigin, resultCard, reviewCall, reviewHref, unread, noneFound } from './site-findings.mjs';

const paras = (list) => list.map((t) => `<p>${t}</p>`).join('\n');
const ul = (list) => `<ul>${list.map((t) => `<li>${t}</li>`).join('')}</ul>`;
const num = (n) => n.toLocaleString('en-US');
const short = (p) => p.title.replace(/ \(.*$/, '');

function card(href, title, text, t, st) {
  const pic = picture(href.split('/')[2], '(min-width:36rem) 20rem, 100vw', true);
  return `<article class="card themed" style="${accentStyle(t)}">${pic || `<div class="motif">${motif(t)}</div>`}
<h3><a class="stretch" href="${href}">${esc(title)}</a></h3>
<p class="chip s-${st.id}">${esc(st.label)}</p><p>${esc(text)}</p></article>`;
}

// ---------------------------------------------------------------------------------------------
export function landing(problems, th, prog, data, known = []) {
  const F = findings(), checked = problems.filter((p) => status(p).id === 'checked');
  const done = Object.fromEntries(data.theorems.map((t) => [t.id, t]));
  const names = (id) => problems.filter((p) => status(p).id === id).map((p) => esc(short(p)));
  const pending = names('pending'), progress = names('progress'), fresh = names('new');
  const groups = menuGroups().filter((g) => g.id !== 'millennium');
  const millennium = th.groups.find((g) => g.id === 'millennium');
  const cards = (g) => problems.filter((p) => th.problems[p.id].group === g.id)
    .map((p) => card(`/p/${p.id}/`, p.title, th.problems[p.id].card, th.problems[p.id], status(p)))
    .concat(known.filter((m) => th.problems[m.id].group === g.id).map((m) => card(`/known/${m.id}/`, m.title, th.problems[m.id].card, th.problems[m.id], ELSEWHERE))).join('\n');
  const mill = prog.problems.map((m) => card(`/millennium/${m.id}/`, m.title, m.card, th.problems[m.id], { id: 'millennium', label: 'Not proved here' })).join('\n');
  const featured = F.featured.map((f) => { const p = checked.find((x) => x.id === f.id); return p ? [f, resultCard(f, p, th.problems[p.id], done[p.id], F.references[p.id]?.[3])] : null; }).filter(Boolean);
  const body = `<main id="main" class="wide home">
<section class="first"><div><h1>Known theorems, proved again in Lean, in the open</h1>
<p class="lead">Here are ${checked.length} proofs of known theorems that a computer has checked to the last step. AI agents wrote them in <a href="https://lean-lang.org/">Lean</a>, a language for exact mathematics. Lean’s kernel, a small program, accepted each one. They range from one-line uses of Lean’s library to proofs of about 1,000 lines. ${noneFound(problems)}</p>
<nav class="ways" aria-label="Three ways in"><a href="#results"><strong>The results</strong><span>The newest, and three more</span></a><a href="/findings/"><strong>What we found</strong><span>And how it compares with others</span></a><a class="ask" href="${reviewHref}"><strong>Human Needed</strong><span>${unread(problems)}</span></a></nav></div>
<aside class="claims" aria-labelledby="claims-h"><h2 id="claims-h">What we do not claim</h2><ul>
<li><strong>No new mathematics is claimed.</strong> Every theorem here was known. Most of them already have a Lean proof elsewhere.</li>
<li><strong>${unread(problems)}</strong> Lean checks the proof, not whether the statement says what it should.</li>
<li><strong>We have proved none of the Millennium problems.</strong></li></ul></aside></section>
<section class="wordsbox" aria-label="Three words that say where a statement comes from"><p>Three words on this site say where a statement comes from:</p>${legendOrigin()}</section>

<section id="results"><h2>The newest results, and three more</h2>
<div class="results">${featured.filter(([f]) => f.size).map(([, h]) => h).join('\n')}</div>
<div class="results three">${featured.filter(([f]) => !f.size).map(([, h]) => h).join('\n')}</div>
<p class="small">The first two are the newest. The other three are known parts of questions by Paul Erdős. We do not claim to be the first with any of them. <a href="/findings/#theorems">All ${checked.length} theorems, with what exists elsewhere</a>.</p>
${reviewCall(problems)}</section>

<section id="start"><h2>Where to start</h2><div class="paths">
<div><h3>Ten minutes</h3><ol><li>Open <a href="/p/mertens-third/">Mertens’ third theorem</a> and read the statement in words and in Lean, side by side.</li><li>See <a href="/findings/#glance">our findings at a glance</a>.</li></ol></div>
<div><h3>One hour</h3><ol><li>Follow the proof of <a href="/p/zeta-classical-zero-free/">the zero-free region</a>. Press a dotted phrase for its definition.</li><li>Read <a href="/findings/">what we found</a>, with the parts that failed and <a href="/findings/#limits">what it does not show</a>.</li><li>Judge <a href="${reviewHref}">one statement</a> in your own field.</li></ol></div>
<div><h3>Check it yourself</h3><ol><li>Copy the project: <a href="${REPO}">the source is public</a>.</li><li>Run <a href="/findings/#check">a few commands</a>. The kernel replays every proof on your computer.</li></ol></div></div></section>

<section class="two"><div><h2>How it works</h2>
<ol class="how">
<li><strong>Lock the statement.</strong> We write the theorem in Lean and record its hash (a fingerprint of the file), so that later changes show. For most theorems here the statement and the proof were published together, so the history cannot show which came first.</li>
<li><strong>Plan.</strong> A large model splits the proof into lemmas and shows that the theorem follows from them. The gaps are marked <code>sorry</code>.</li>
<li><strong>Prove.</strong> One or more agents close the gaps. An agent is a language model that works by itself with tools. Lean checks every attempt.</li>
<li><strong>Check.</strong> A script compares the statement with the locked one, and the kernel replays the whole proof. Only then does a page say “checked”.</li>
<li><strong>Record.</strong> Plans, dead ends and costs are kept, so that anyone can follow the work or continue it.</li>
</ol></div><div>${picture('home', '(min-width:60rem) 30rem, 100vw', true) ? `<figure class="scene">${picture('home', '(min-width:60rem) 30rem, 100vw', true)}<figcaption>The two characters in our pictures. The pink axolotl is Tlatoāni, who tests each block before it goes in. The small robot is Mācron, who shows where the next one goes. A block stands for one step of a proof.</figcaption></figure>` : scene('hello')}<p>The agents run on Tillandsias, a platform that gives each project its own safe workspace. A weak agent can waste time there. What it writes still has to pass the kernel.</p></div></section>
<section class="two"><div><h2>What works today</h2>
${ul([
    `${checked.length} theorems are checked by the Lean kernel here, the last time on ${day(checked[0].check.checkedAt)}.`,
    pending.length ? `Written in full, with the full check still to finish, so not counted as proved: ${pending.join('; ')}.` : '',
    progress.length ? `In progress, with the statement in Lean and the proof not finished: ${progress.join('; ')}.` : '',
    fresh.length ? `Not started: ${fresh.join('; ')}.` : '',
    'A search finds lemmas of Lean’s library by their meaning. <a href="/findings/#search">How good it is, beside others</a>.',
    '<a href="/progress/">The progress page</a> shows when each proof was finished, who wrote it, and what is slow today.'].filter(Boolean))}
</div><div><h2>Not yet</h2>
${ul([
    'We have not shown that the better search makes proving faster. <a href="/findings/#proving">When we offered it, no agent used it</a>.',
    'Local models have not yet contributed to a proof that is shown here. Large cloud models wrote nearly all of them.',
    'One trial says that several agents are quicker than one and cost more. One trial is not enough.',
    'No page says how likely it is that a proof will be found. We have <a href="/centilean/#chance">too few finished searches</a> to work that out. That page is about CentiLEAN, our proposal for writing down how far a search for a proof has come.'])}
</div></section>
<section id="problems"><h2>All problems</h2>
${groups.map((g) => `<h3 class="grouphead">${esc(g.title)}</h3><p class="small">${esc(g.blurb)}</p><div class="cards">${cards(g)}</div>`).join('\n')}
<h3 class="grouphead">${esc(millennium?.title ?? 'Millennium problems')}</h3><p class="small">${esc(millennium?.blurb ?? 'We have proved none of them.')} Each page reports what others have claimed, as of ${day(prog.problems.map((m) => m.asOf ?? prog.asOf).sort()[0])}.</p>
<div class="cards">${mill}</div></section>
</main><footer class="wide"><p><a href="${REPO}">Source and history</a>. <a href="/board/">Live board</a> (an interactive view that needs JavaScript).</p></footer>`;
  return shell({ title: 'Lean progress board', description: `${checked.length} known theorems, proved in Lean by AI agents and checked by the Lean kernel: what is known, what is ours, and what nobody has reviewed yet.`, current: '/', assets: ['/findings.css'], body });
}

// ---------------------------------------------------------------------------------------------
export function millennium(m, t, prog) {
  // Known theorems of ours about the same subject, each with what its title leaves out (may be empty) and what it does not say. Only those that Lean's full check accepted.
  const ours = (m.ours ?? []).map(([id, says, not]) => [get().problems.find((p) => p.id === id), says, not]).filter(([p]) => p && status(p).id === 'checked');
  const body = `<main id="main">
${hero(m.id, t, `<p class="kicker">Millennium problems · <span class="chip s-millennium">Not proved here</span></p>
<h1>${esc(m.title)}</h1>`)}
<p class="note"><strong>We have proved none of the Millennium problems.</strong> This page reports what others have proved or claimed, as our research notes recorded it on ${day(m.asOf ?? prog.asOf)}. This field moves fast. The page has no check marks, because we checked none of these claims.</p>
<h2 id="question">The question</h2><p class="lead">${esc(m.question)}</p>
${drawing(m.id, t)}<h2 id="claimed">What others have proved or claimed</h2>${ul(m.claimed.map(esc))}
<h2 id="accepted">What is accepted</h2>${[m.accepted].flat().map((x) => `<p>${esc(x)}</p>`).join('\n')}
<p class="small">${esc(prog.clayRules)}</p>
${ours.length ? `<h2 id="ours">Known theorems on the same subject, checked here</h2><p>Each was known long before. None of them answers the question above, and none is a part of an answer.${m.oursAbout ? ` ${esc(m.oursAbout)}` : ''}</p>
<ul>${ours.map(([p, says, not]) => `<li><a href="/p/${p.id}/">${esc(p.title)}</a>.${says ? ` ${esc(says)}` : ''} <strong>What it does not say:</strong> ${esc(not)}</li>`).join('\n')}</ul>
` : ''}<h2 id="lean">The statement in Lean</h2><p>${esc(m.lean)}</p>
<h2 id="plan">What we plan to contribute</h2>${m.plan.map((x) => `<p>${esc(x)}</p>`).join('\n')}
<p class="small">A plan is not a result. Outward steps, such as pull requests or announcements, wait for the project owner.</p>
<h2 id="sources">Sources</h2>
<p class="small">All read on ${day(m.asOf ?? prog.asOf)}, through our research notes. Some were seen only in search summaries, which our notes say are leads and not evidence.</p>
<ul>${m.sources.map(([title, url]) => `<li><a href="${esc(url)}">${esc(title)}</a></li>`).join('')}</ul>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: `${m.title} · Lean progress board`, description: `${m.card} We have proved none of the Millennium problems. This page reports what others have claimed as of ${day(m.asOf ?? prog.asOf)}.`, current: `/millennium/${m.id}/`, themed: true, style: accentStyle(t), body });
}

// A famous theorem that others have proved, and in Lean too, but not this project (lean/landmarks.json).
export function landmark(m, t, lm, th) {
  const group = th.groups.find((g) => g.id === t.group);
  const body = `<main id="main">
<div class="hero"><div class="motif">${motif(t)}</div><div>
<p class="kicker">${esc(group.title)} · <span class="chip s-elsewhere">${ELSEWHERE.label}</span></p>
<h1>${esc(m.title)}</h1></div></div>
<p class="note"><strong>This theorem is not proved here.</strong> Others have proved it, and in Lean too. This page reports what they did, as our research notes recorded it on ${day(lm.asOf)}, and what we do with it. It has no check marks, because we did not check those proofs.</p>
<h2 id="question">The theorem</h2><p class="lead">${esc(m.question)}</p>
<h2 id="history">How it was proved</h2>${ul(m.history.map(esc))}
<h2 id="lean">In Lean</h2>${ul(m.lean.map(esc))}
<h2 id="here">What we do here</h2>${m.plan.map((x) => `<p>${esc(x)}</p>`).join('\n')}
${m.ours.length ? `<ul>${m.ours.map((id) => `<li><a href="/p/${esc(id)}/">${esc(th.problems[id]?.card ?? id)}</a></li>`).join('')}</ul>` : ''}
<h2 id="sources">Sources</h2>
<p class="small">${esc(m.sourcesNote)}</p>
<ul>${m.sources.map(([title, url, note]) => `<li><a href="${esc(url)}">${esc(title)}</a>. ${esc(note)}</li>`).join('')}</ul>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: `${m.title} · Lean progress board`, description: `${m.card} Proved elsewhere, in Lean too; not proved here.`, current: `/known/${m.id}/`, themed: true, style: accentStyle(t), body });
}

// ---------------------------------------------------------------------------------------------
export function fallback() {
  const groups = menuGroups();
  const body = `<main id="main"><h1>All problems</h1>
<p class="lead">These are all theorems and problems on this site, group by group. The menu of every page leads here. The <a href="/">home page</a> shows them as cards. This page works without JavaScript.</p>
${groups.map((g) => `<section class="names" id="${g.id}"><h2>${esc(g.title)}</h2><p class="small">${esc(g.blurb)} Here: ${groupCount(g)}.</p>\n<ul>${g.items.map((x) => groupItem(x)).join('')}</ul></section>`).join('\n')}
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
  const run = (id, name) => `<a href="/p/${id}/">${name}</a>`;
  const rows = [ // counted by Lean on 20 December 2026; tokens from the journals
    [run('erdos-1084-easy-upper-d2', 'Erdős 1084'), 'Proved and checked', '5 of 5', '0', '0', num(265403)],
    [run('erdos-889-v0-gt-1', 'Erdős 889'), 'Proved and checked', '5 of 5', '0', '0', num(58629)],
    [run('erdos-269-infinite', 'Erdős 269'), 'Proved and checked', '13 of 13', '0', '0', num(169658)],
    [run('erdos-835', 'Erdős 835'), 'Proved and checked', '10 of 10', '0', '0', num(154521)],
  ];
  const X = findings().search.stats.all;
  const tree = { motif: 'choice-tree', caption: 'A tree of choices. Each plan is a choice, and each plan needs all of its lemmas.' };
  const body = `<main id="main">
${hero('centilean', tree, '<p class="kicker">How we measure progress</p><h1>CentiLEAN</h1>')}
<p class="note"><strong>This is a proposal under review.</strong> The first version was <a href="#review">taken apart by an AI agent that had no part in the design</a> and repaired. The repaired version has not been reviewed again, and only a first small version is built. The numbers on this page are real.</p>
<p class="lead"><strong>In two sentences.</strong> CentiLEAN is a way to write down how far the search for a proof has come: what is checked, what is open, what turned out to be false, and what it cost. It is a list of plain counts, not a score, and it never shows a chance of success.</p>
<p>When a person or a team of agents works on a proof, “how far along are we?” has no simple answer. CentiLEAN is our attempt to say what we know, what we guess, and which is which.</p>
<nav class="onpage" aria-label="On this page"><a href="#for">What it is for</a><a href="#origin">Where it comes from</a><a href="#engine">The engine</a><a href="#idea">The centipawn</a><a href="#game">Not a game</a><a href="#state">What we track</a><a href="#chance">No chance shown</a><a href="#blunder">Blunders</a><a href="#attack">Attacks</a><a href="#proved">What is proved</a><a href="#review">How it failed</a><a href="#example">Our runs</a><a href="#machine">Our machines</a><a href="#resume">Resume</a></nav>
${centileanTop()}

<h2 id="idea">The centipawn, in detail</h2>
${paras([
    'Chess engines such as Stockfish report a score in centipawns. A centipawn began as a hundredth of a pawn. Since the engine’s evaluation became a neural network, that stopped working: the score needed for an even chance of winning drifted from 113 in June 2020 to 167 in July 2022.',
    'Stockfish 15.1 fixed the meaning. Now 100 centipawns means that the engine has an even chance of winning from that position, in games of the engine against itself at a set speed. The scale was fitted to about 340 million positions taken from 5.6 million games.',
    'Three lessons carry over. A unit named after one thing can lose its meaning, so it must be tied to outcomes. The tie drifts when the evaluator changes, so it must be refitted. And the number describes one player, one opponent and one setting, not the position itself.'])}

<h2 id="game">A proof search is not quite a two-player game</h2>
${paras([
    'A proof can be drawn as a tree. A goal can be reached by several plans, and one working plan is enough. A plan needs all of its lemmas, and one false lemma ends it. In the jargon, goals are “or” nodes and plans are “and” nodes. Chess is the special case where “and” means “the worst of them”.',
    'But nobody chooses the worst lemma against us. A lemma was true or false before we looked. So a number here is a measure of our own ignorance, not a score against an opponent. Also, two plans can share a lemma, and then one failure sinks both. A chess move never works like that.'])}

<h2 id="state">What we track</h2>
${drawing('centilean', tree)}
<p>CentiLEAN is a record of a search, in plain counts. It is not a score. Everything in it is read from Lean or from the journal.</p>
<div class="scroll"><table><thead><tr><th>What</th><th>In plain words</th></tr></thead><tbody>
<tr><td><strong>Where the goal stands</strong></td><td>Proved, being worked on, in need of a new plan, or refuted. Only a counterexample to the goal itself can refute it.</td></tr>
<tr><td><strong>Lemmas checked</strong></td><td>How many Lean has accepted, each counted once, and how many of them a current plan still uses.</td></tr>
<tr><td><strong>Lemmas open or suspect</strong></td><td>A suspect lemma has a possible counterexample that Lean has not confirmed. Nobody works on proving it until that is settled.</td></tr>
<tr><td><strong>Plans</strong></td><td>How many are alive and how many have died. Dead plans stay on the list.</td></tr>
<tr><td><strong>Blunders so far</strong></td><td>Lemmas that turned out to be false. This count never goes down.</td></tr>
<tr><td><strong>Effort</strong></td><td>Failed attempts, and tokens used out of the budget that was set before the run.</td></tr>
<tr><td><strong>Attacks</strong></td><td>Whether anyone looked for a counterexample, how, and how far.</td></tr>
</tbody></table></div>
<p class="small">None of this is a chance of success. One open lemma can hold all the difficulty, and nothing here measures that.</p>

<h2 id="next">Choosing what to do next</h2>
${stepPictures('centilean')}
${paras([
    'The same record gives advice: attack a suspect lemma first, write a new plan when every plan has died, stop when the budget is spent, and otherwise work on the lemma that looks cheapest and has failed least.',
    'That last rule is fair, and Lean has checked the proof. However badly the other lemmas go, no open lemma is left waiting for ever. Fair does not mean clever: the rule cannot promise to pick the best lemma.'])}

<h2 id="chance">Why no chance of success is shown</h2>
${paras([
    'Our first version had a chance in it, worked out from the chances of the lemmas. The review showed that its definition and its proof were about different things, so we took it out.',
    'It can return only as Stockfish does it: as how often whole runs of the same kind really ended in a checked proof. That needs at least 30 finished runs of a kind, with some failures among them. We have four recorded runs, each of a different problem. The later theorems were proved in one go and were not recorded in this way.'])}

${scene('fog')}
<h2 id="blunder">What a blunder is</h2>
${paras([
    'A blunder is a lemma that Lean shows to be false. It ends every plan that uses the lemma. It does not end the goal: the page then says “Every plan so far was refuted. The theorem itself has not been refuted. A new plan is needed.”',
    'The lemmas already checked are still true. They wait, unused, until a new plan picks them up, and they are never counted twice.',
    'None of the plans recorded here was refuted. That is not evidence that our planners are good: most lemmas were never attacked.'])}

<h2 id="attack">Attacking our own lemmas</h2>
<p>The best time to find a false lemma is before anyone tries to prove it. So we measured which attacks work, on 36 false lemmas written to look like honest mistakes, and 14 true ones:</p>
<div class="scroll"><table><thead><tr><th>Attack</th><th>False lemmas caught, of 36</th></tr></thead><tbody>
<tr><td>Simple Lean tactics on the opposite statement</td><td>0</td></tr>
<tr><td>Random testing with Lean’s <code>plausible</code></td><td>3</td></tr>
<tr><td>A search through small numbers</td><td>26 suspected, 15 confirmed by a cheap check</td></tr>
</tbody></table></div>
<p>No true lemma was accused. The search through small numbers now comes first in the design. It cannot touch lemmas about things a computer cannot list, such as infinite sums, and the page will say “could not be searched” for those. The false lemmas were chosen to be quick to settle, so the real success rate is probably lower.</p>

<h2 id="proved">What is proved, and what cannot be</h2>
<p>The rules are modelled in Lean, in <a href="${REPO}/blob/main/lean/CentiLean/Core.lean">a file anyone can check</a>. Among other things, it proves that:</p>
${ul([
    'a false lemma ends exactly the plans that use it;',
    'when every plan has died, the goal needs a new plan and is not refuted, and a new plan brings it back;',
    'the history only grows: effort, failed attempts, checked lemmas, blunders and dead plans never go down;',
    'a suspect lemma changes nothing until Lean has confirmed it;',
    'the rule for choosing the next lemma is fair.'])}
<p>It also shows by example that some tempting rules fail, such as multiplying the chances of the lemmas.</p>
<p><strong>What no proof can give:</strong> that a lemma is easy, that an attack would have found the mistake, or that nobody missed a better plan.</p>

<h2 id="review">How the first version failed</h2>
<p>An agent that had no part in the design tried to break it on 20 December 2026. The proved rules held, but the measure had real gaps, and this page describes the repaired version:</p>
${ul([
    'It did not record effort or past blunders, so a fresh start and a third rescue attempt looked the same.',
    'Its rule for choosing the next lemma had no memory, and could pick the same failed lemma for ever.',
    'It showed “fewest lemmas left” as progress, although that number can rise when a plan gets better.',
    'It treated the death of a plan as the death of the goal.'])}

<h2 id="example">The four runs we recorded</h2>
<p>Each of these runs had one plan, so a single false lemma would have sent it back to planning. The counts below are from 21 December 2026. The tokens are those of the first cloud runs only; <a href="/progress/">the progress page</a> has the rest.</p>
<div class="scroll"><table><thead><tr><th>Run</th><th>Where it stands</th><th>Lemmas checked</th><th>Open</th><th>Blunders</th><th>Tokens used</th></tr></thead><tbody>
${rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join('')}</tr>`).join('\n')}
</tbody></table></div>
${ul([
    'Erdős 1084 at 08:45:26 shows why counts need care. Four of five lemmas were checked, which looks nearly done. Had the fifth been false, a new plan would have been needed, with those four waiting unused.',
    'In Erdős 835, proving one lemma made three others valid at once: they were large checked searches that rested on it.',
    'The tokens of the session that coordinates the agents are not counted.'])}

<h2 id="machine">How we tuned this for our own computers</h2>
<p>The first swarm of local models proved none of its 17 lemmas. So before trying again we measured where the time and the memory went. The numbers are from one workstation with a 24 GB graphics card and 64 GB of memory, from 20 to 23 December 2026. ${origin('measured')}</p>
<div class="scroll"><table><thead><tr><th>Question</th><th>What we measured</th><th>What we do now</th></tr></thead><tbody>
<tr><td><strong>Was Lean too slow for the models?</strong></td><td>Not for the ones that think first. Two Kimina 8B workers ran for 11 hours in all, and 107 of their 299 replies were cut off before an answer.</td><td>Lean’s own tactics go first, because they cost no tokens. A cloud model plans. Local models get small steps.</td></tr>
<tr><td><strong>What does one check cost?</strong></td><td>A new Lean needs about 3 seconds, nearly all of it to start and load Mathlib, the library of known results. BFS-Prover, which works in tiny steps, paid this 1,413 times.</td><td>Keep one Lean running. On 55 files it gave the same verdicts as a new Lean each time, in 0.09 seconds instead of 3.1 for a typical file. Since 22 December every prover asks it first, and falls back to a new Lean if it does not answer.</td></tr>
<tr><td><strong>How much memory does Mathlib need?</strong></td><td>4.2 GB for one Lean, but only about 0.15 GB of that is its own. The rest is files that several can share.</td><td>Two or three checks side by side in 16 GB.</td></tr>
<tr><td><strong>Why did the last check of two proofs die?</strong></td><td>The kernel replayed every file of a proof at once, and ran out of memory even at 47 GB.</td><td>One file at a time, so both proofs pass in 16 GB. While we work, a second replay loads Mathlib once for all files: 8 seconds instead of 153 for the first 20 proofs.</td></tr>
<tr><td><strong>Can a model find a lemma whose name it does not know?</strong></td><td>Our search covers 350,136 Mathlib statements. With one model it had the right one among the first ten for ${X.search.first.n10} of ${X.questions} public questions. With a second model beside it, made for Mathlib, it has ${X.search.both.n10}. A larger general model did not help.</td><td>Keep both. A new question takes 0.8 seconds instead of 0.03. <a href="/findings/#search">The test, and how we compare</a>.</td></tr>
</tbody></table></div>
<h3>Why this fits a small fleet</h3>
${paras([
    'The work splits by what each computer has. Checking a proof needs memory and no graphics card. Searching needs a graphics card for a short while, and the index is built once for everyone. Planning needs a large model, and that is the part we buy from the cloud, in small amounts.',
    'None of this has to be trusted. A loaded Lean, a search or a weak model can only suggest a proof. A new Lean and the kernel still check every proof from the start, so a mistake in a fast tool costs time and never a false result.',
    'CentiLEAN gains from it too. Trying to refute a lemma means many small checks, and at a tenth of a second each we can afford that for every step of a plan before a model is paid to prove it.'])}
<h3>What we got wrong</h3>
${ul([
    'We first blamed the memory limit for the failed check. The cause was our own script, which replayed everything at once.',
    'Our rule for giving up on a lemma also counted failures that were our own fault. One proof was right, but our compiled files were out of date, so the check refused it. After 20 failures, most of them of this kind, the rule held that lemma back. A failure of our tools should not count as a failed attempt.',
    'Our first test of the loaded Lean made it look slower than a new one. It reloads when the list of imports changes, and our test changed it for almost every file.'])}
<p><strong>Tested since, and not shown:</strong> that a better search makes anyone prove faster. In blind runs on 23 December, four theorems took 234 seconds with it and 238 without, and none of those who had it used it. A loaded Lean does save time: writing is now the slow part. <a href="/findings/#proving">The runs, with our wrong predictions</a>.</p>
<p><strong>Not tested yet:</strong> whether CentiLEAN’s own rules help. No run has compared the same lemmas with and without them.</p>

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
    'A first small version, <code>scripts/centilean.lua</code>, has chosen the order of work in our local swarm since the evening of 20 December. Before the parts of a new plan become lemmas, it tries small numbers against them. On seven lemmas made up as a test, it caught all five false ones and flagged neither true one. It has not been shown to help on a real problem: the lemmas open at the time were about sets of primes and real numbers, which small numbers cannot test.'])}
${centileanAround()}
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: 'CentiLEAN · Lean progress board', description: 'A proposal for recording the search for a proof: what is checked, what is open, what went wrong and what it cost. No chance of success is shown. Under review.', current: '/centilean/', themed: true, style: accentStyle({ accent: '#455a64', accentDark: '#b0c4ce' }), body });
}
