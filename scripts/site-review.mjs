// The page /review/, "Needs quick human review!", and the small mark that leads to it from other pages.
// Lean checks proofs. Whether a Lean statement says what we claim in words, only a person can tell. The texts are in
// lean/review-guide.json. Who has read what is in lean/reviews.json, which only a person edits.
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { declarations, named, math } from './proof-page.mjs';
import { ROOT, REPO, read, esc, day, shell, picture, themes, motif, accentStyle } from './site-lib.mjs';

const PAGE = 'https://lean.tlatoani.net/review/';
export const guide = () => JSON.parse(read('lean/review-guide.json'));

// ---- who has read what ------------------------------------------------------------------------------
const facts = () => ({
  modules: Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module])),
  problems: JSON.parse(read('assets/problems.json')).problems,
  reviews: JSON.parse(read('lean/reviews.json')),
  lock: Object.fromEntries(read('lean/statements.lock').trim().split('\n').map((l) => l.split(/\s+/).reverse())),
  imports: (file) => [...read(`lean/${file}`).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((m) => `LeanBoard/Defs/${m[1]}.lean`),
});
let known;
// The files that fix what a theorem says: its statement, then the definitions it uses.
const filesOf = (id, f) => { const s = `LeanBoard/Statements/${f.modules[id]}.lean`; return [s, ...f.imports(s)]; };

// The review of the statement as it is now, or null. An old one does not count: the hashes must be the locked ones.
// A statement means what its definitions make it mean, so an entry also names those: "defs": { "<file>": "<sha256>" }.
export function reviewOf(id, f = (known ??= facts())) {
  const [stmt, ...defs] = filesOf(id, f);
  const mine = f.reviews.filter((r) => r.file === stmt && r.sha256 === f.lock[stmt]);
  for (const r of mine) if (defs.some((d) => !r.defs?.[d])) throw new Error(`lean/reviews.json: the review of ${stmt} must also give the hash of ${defs.join(' and ')}, as "defs"`);
  return mine.filter((r) => defs.every((d) => r.defs[d] === f.lock[d])).sort((a, b) => a.date.localeCompare(b.date)).pop() ?? null;
}
const proved = (f) => f.problems.filter((p) => p.check?.level === 'kernel-checked');

/** A small link for cards, proof pages and findings. Empty for a problem without a checked proof. */
export function reviewBadge(id, f = (known ??= facts())) {
  if (!proved(f).some((p) => p.id === id)) return '';
  const r = reviewOf(id, f);
  return `<a class="chip ${r ? 's-checked' : 's-pending'}" href="/review/#${esc(id)}">${r ? `Statement read by a person on ${day(r.date)}` : 'Needs quick human review'}</a>`;
}
/** { read, of }: how many of the theorems with a proof here have a statement that a person has read. */
export function reviewCount(f = (known ??= facts())) {
  const all = proved(f);
  return { read: all.filter((p) => reviewOf(p.id, f)).length, of: all.length };
}

// ---- the answer: a GitHub issue, or a text to send -----------------------------------------------------
export const TEMPLATE = 'statement-review.yml';
export const FIELDS = ['theorem', 'commit', 'hash', 'answers']; // ids in .github/ISSUE_TEMPLATE/statement-review.yml
const answers = (t) => t.questions.map((q, i) => `${i + 1}. ${q}\nYes / no / not sure: `).join('\n\n');
export function issueUrl(t, p, version) {
  const q = { template: TEMPLATE, title: `Statement review: ${p.title}`, theorem: `${p.title} (${t.id})`, commit: version.commit, hash: version.hashes, answers: answers(t) };
  return `${REPO}/issues/new?${Object.entries(q).map(([k, v]) => `${k}=${encodeURIComponent(v)}`).join('&')}`;
}
export const plainText = (t, p, version) => `Review of a Lean statement: ${p.title}
${PAGE}#${t.id}
Commit: ${version.commit}
Hash:
${version.hashes}

${answers(t)}

Anything else:

May the public record name you, and how? (leave empty for no):
`;

// ---- the page -----------------------------------------------------------------------------------------
const inline = (s) => s.split(/(\$[^$]+\$|`[^`]+`)/).map((x) => (x.startsWith('$') ? math(x.slice(1, -1)) : x.startsWith('`') ? `<code>${esc(x.slice(1, -1))}</code>` : esc(x))).join('')
  .replace(/\*\*(.+?)\*\*/g, '<strong>$1</strong>');
const list = (items) => `<ul>${items.map((x) => `<li>${inline(x)}</li>`).join('\n')}</ul>`;
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;

// The statement and the definitions it needs, straight from the Lean files.
export function lean(id, f = (known ??= facts())) {
  const [stmt, ...defs] = filesOf(id, f);
  const src = read(`lean/${stmt}`), L = src.split('\n'), [t] = declarations(src);
  const all = new Map(defs.flatMap((file) => {
    const text = read(`lean/${file}`), lines = text.split('\n'), base = file.split('/').pop().replace('.lean', '');
    return declarations(text).map((d) => [d.name, { ...d, key: `${base}:${d.name}`, code: lines.slice(d.start, d.end).join('\n'), body: lines.slice(d.at, d.end).join('\n') }]);
  }));
  // named() takes a one-letter name for a variable where it looks like one. Here all of them are definitions.
  const letters = (code, self) => [...all.values()].filter((d) => d.name.length === 1 && d.name !== self && new RegExp(`(?<![\\p{L}\\p{N}_'.])${d.name}(?![\\p{L}\\p{N}_'])`, 'u').test(code));
  const used = new Set(), look = (code, self) => { for (const d of [...named(code, all, self, false), ...letters(code, self)]) if (!used.has(d)) { used.add(d); look(d.body, d.name); } };
  look(L.slice(t.at, t.split).join('\n'), t.name);
  return { files: [stmt, ...defs], context: L.filter((l) => /^variable /.test(l)), whole: L.slice(t.start, t.end).join('\n'),
    claim: L.slice(t.at, t.split).join('\n').replace(/\s*:=(\s*by)?\s*$/, ''), defs: [...all.values()].filter((d) => used.has(d)) };
}

// The commit that last changed the files, so that the page stays the same until they change.
function versionOf(files, lock) {
  for (const p of files) if (createHash('sha256').update(read(`lean/${p}`)).digest('hex') !== lock[p]) throw new Error(`lean/${p} is not the locked one`);
  const commit = execFileSync('git', ['-C', ROOT, 'log', '-1', '--format=%H', '--', ...files.map((p) => `lean/${p}`)], { encoding: 'utf8' }).trim();
  return { commit, hashes: files.map((p) => `${p} ${lock[p]}`).join('\n') };
}

function entry(t, p, i, colour, f, g, th) {
  const code = lean(t.id, f), v = versionOf(code.files, f.lock), pre = (c) => colour(c).replace('class="shiki"', 'class="shiki stmt"');
  const reading = (rows) => `<dl class="read">${rows.map(([c, r]) => `<div><dt><code>${esc(c)}</code></dt><dd>${inline(r)}</dd></div>`).join('\n')}</dl>`;
  return `<details class="rev themed" style="${accentStyle(th.problems[t.id])}"${i ? '' : ' open'}><summary><h3>${i + 1}. ${esc(p.title)}</h3></summary>
<div class="anchor" id="${esc(t.id)}"><p>${reviewBadge(t.id, f)} <span class="small">${esc(t.subject)}. You should know ${esc(t.know)}.</span></p>
<div class="says"><div><h4>What we claim, in words</h4><p>${inline(t.words)}</p>
<p class="small">For everybody, on its own page: “${esc(p.plain)}”</p></div><div class="motif">${motif(th.problems[t.id])}</div></div>
<div class="formula">${math(t.tex, true)}</div>
<div class="weak"><h4>What is weak about it, as far as we know</h4>${list(t.weak)}</div>
<h4>The exact Lean statement</h4>
${code.context.map(pre).join('')}${pre(code.whole)}
<h4>Read it piece by piece</h4>${reading(t.lines)}
${code.defs.length ? `<h4>The definitions it uses</h4>${code.defs.map((d) => `<p>${inline(g.definitions[d.key])}</p>${pre(d.code)}`).join('\n')}` : '<p class="small">Everything else in it comes from Mathlib, Lean’s library of mathematics.</p>'}
${t.traps.length ? `<h4>Where Lean could mislead you here</h4>${list(t.traps)}` : ''}
<div class="ask"><h4>Our questions</h4><p>Yes, no, or not sure:</p><ol>${t.questions.map((q) => `<li>${esc(q)}</li>`).join('\n')}</ol>
<p><a class="btn go" href="${esc(issueUrl(t, p, v))}" target="_blank" rel="noopener">Answer on GitHub (new tab)</a></p>
<p class="small"><strong>An issue is public</strong>, and so is your GitHub name. The questions are filled in for you. You need a GitHub account, and nothing is sent until you press GitHub’s own button.</p>
<details><summary>No GitHub account? Copy this text</summary><p>Click the text to select all of it, copy it, write your answers in, and send it to the person who gave you this link. If nobody did, please use GitHub.</p>
<pre class="plain take" tabindex="0" role="group" aria-label="The questions as plain text">${esc(plainText(t, p, v))}</pre></details></div>
<p class="small">Your answer counts for this text only: ${code.files.map((x) => `<a href="${REPO}/blob/${v.commit}/lean/${x}">${esc(x.split('/').pop())}</a>, hash <code title="${f.lock[x]}">${f.lock[x].slice(0, 12)}…</code>`).join('; ')}. <a href="/p/${esc(t.id)}/">The proof, explained</a>. <a href="#list">Back to the list</a>.</p></div></details>`;
}

export function reviewPage(colour) {
  const f = (known ??= facts()), g = guide(), th = themes(), n = reviewCount(f), all = proved(f);
  const missing = all.filter((p) => !g.theorems.some((t) => t.id === p.id));
  if (missing.length) throw new Error(`lean/review-guide.json: no entry for ${missing.map((p) => p.id).join(', ')}`);
  const ts = g.theorems.map((t) => [t, all.find((p) => p.id === t.id)]).filter(([, p]) => p);
  const first = ts.find(([t]) => !reviewOf(t.id, f)) ?? ts[0], pic = picture('review', '(min-width:50rem) 48rem, 100vw');
  const row = ([t, p]) => { const c = lean(t.id, f), lines = c.claim.split('\n').length + c.defs.reduce((a, d) => a + d.body.split('\n').length, 0);
    return `<li><a href="#${esc(t.id)}">${esc(p.title)}</a> <span class="small">${esc(t.subject)}. ${plural(lines, 'line')} of Lean${c.defs.length ? `, with ${plural(c.defs.length, 'definition')}` : ''}.${reviewOf(t.id, f) ? ' <strong>Read by a person.</strong>' : ''}</span></li>`; };
  return shell({
    title: 'Needs quick human review! · Lean progress board', current: '/review/', assets: ['/review.css'],
    description: `Lean checked our proofs. Nobody has checked that the Lean statements say what we claim. ${n.read} of ${n.of} read by a person.`,
    body: `
<main id="main">
${pic ? `<figure class="scene">${pic}</figure>` : ''}
<div class="intro"><p class="kicker">For mathematicians. You need no Lean.</p><h1>Needs quick human review!</h1>
<p class="lead">Lean, a program that checks proofs, has accepted our proofs of ${n.of} known theorems. It confirms that each proof proves the statement written in Lean. It cannot tell whether that statement says what we claim in words. ${n.read ? 'For most of them, nobody' : 'Nobody'} has checked that yet. You can.</p>
<p class="count"><strong>${n.read} of ${n.of}</strong> read by a person</p>
<p><a class="btn go" href="#${esc(first[0].id)}">Start with one: ${esc(first[1].title)}</a></p></div>
<nav class="onpage" aria-label="On this page"><a href="#how">How it works</a><a href="#list">The list</a><a href="#read-lean">Reading Lean</a><a href="#limits">Our limits</a><a href="#next">What happens next</a></nav>

<section id="how"><h2>How it works</h2><ol>
<li>Pick a theorem from your field. One is a real help.</li>
<li>Read our claim in words, then the Lean statement. We explain every piece of it.</li>
<li>Answer three or four questions with yes, no or not sure.</li></ol>
<p>You do <strong>not</strong> need to check the proof, install anything or learn Lean. Checking the proof line by line is Lean’s part.</p></section>

<section id="list"><h2>The list</h2><p>In the order that we would like them read. The first are short or matter most to us. Your own field comes before our order.</p>
<ol class="todo">${ts.map(row).join('\n')}</ol></section>

<section id="read-lean"><h2>Enough Lean to read a statement</h2>
<dl class="read">${g.glossary.map(([a, b]) => `<div><dt>${inline(a)}</dt><dd>${inline(b)}</dd></div>`).join('\n')}</dl>
<h3>The trap to know about</h3>${g.junk.map((x) => `<p>${inline(x)}</p>`).join('\n')}</section>

<section id="theorems"><h2>The theorems</h2>
${ts.map(([t, p], i) => entry(t, p, i, colour, f, g, th)).join('\n')}</section>

<section id="limits"><h2>Our limits, said plainly</h2><ul>
<li><strong>There is no new mathematics here.</strong> All ${n.of} theorems were known. For nearly all of them, other people have a Lean proof of the same or a stronger result. <a href="${REPO}/blob/main/plan/prior-art.md">What we found, and where we could not look</a>.</li>
<li><strong>${n.read ? `A person has read ${n.read} of the ${n.of} statements` : 'No person has reviewed any of these statements'}.</strong> AI models wrote most of them, and copied the others from a public collection. They also wrote the words, the readings and the lists of weaknesses on this page. Those can be wrong too.</li>
<li><strong>The proofs were written by AI models</strong>, and many are hard to read. We do not offer them as good exposition.</li>
<li><strong>The models may have learnt these proofs from books.</strong> The proofs are no evidence that a model can find something new.</li>
<li><strong>Everything was checked on one computer.</strong> Nobody else has told us that they repeated it. You can: each proof page says how.</li>
<li><strong>Some things are trusted, not proved:</strong> Lean’s three standard axioms, the kernel (the small part of Lean that checks each proof), and the definitions in Mathlib, Lean’s library.</li></ul></section>

<section id="next"><h2>What happens with your answer</h2><ul>
<li>A person of this project reads it. If it says that the statement is right, they record the review by hand, and the mark on the theorem changes to “Statement read by a person”, with the date.</li>
<li><strong>A “no” is the most useful answer.</strong> Then the statement or our words must change, and a changed statement needs a new proof.</li>
<li>One yes does not prove that a statement is correct. It means that one more person has looked.</li>
<li>A review counts only for the exact text that you read. We record its hash, a fingerprint of the file. If the text changes, the review no longer counts.</li>
<li>This page has no form and no tracking. We learn only what you send.</li></ul>
<p>Thank you. This is the part that no program can do for us.</p></section>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`,
  });
}
