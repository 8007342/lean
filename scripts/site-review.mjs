// The pages /human-needed/ (design: openspec/changes/human-needed/), and the small mark that leads to them from other pages.
// Lean checks proofs. Whether a Lean statement says what we claim in words, only a person can tell. The texts are in
// lean/review-guide.json. Who has read what is in lean/reviews.json, which only a person edits.
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { declarations, named, math } from './proof-page.mjs';
import { ROOT, REPO, read, esc, day, shell, picture, themes, motif, accentStyle } from './site-lib.mjs';
import { checkAll, exampleNote, examples } from './human-examples.mjs';
import { around, KINDS, LEVELS, bare, cardData, checkCards, common, markLean, markMath } from './human-cards.mjs';

const PAGE = 'https://lean.tlatoani.net/human-needed/';
export const guide = () => JSON.parse(read('lean/review-guide.json'));

// ---- who has read what ------------------------------------------------------------------------------
export const facts = () => ({
  modules: Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module])),
  problems: JSON.parse(read('assets/problems.json')).problems,
  reviews: JSON.parse(read('lean/reviews.json')),
  lock: Object.fromEntries(read('lean/statements.lock').trim().split('\n').map((l) => l.split(/\s+/).reverse())),
  imports: (file) => [...read(`lean/${file}`).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((m) => `LeanBoard/Defs/${m[1]}.lean`),
});
let known;
// The files that fix what a theorem says: its statement, then the definitions it uses, also those that a file of definitions imports.
export function filesOf(id, f) {
  const all = new Set([`LeanBoard/Statements/${f.modules[id]}.lean`]);
  for (const file of all) for (const d of f.imports(file)) all.add(d); // a Set also visits what is added on the way
  return [...all];
}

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
  return `<a class="chip ${r ? 's-checked' : 's-pending'}" href="/human-needed/${esc(id)}/">${r ? `Statement read by a person on ${day(r.date)}` : 'Human Needed: not read yet'}</a>`;
}
/** { read, of }: how many of the theorems with a proof here have a statement that a person has read. */
export function reviewCount(f = (known ??= facts())) {
  const all = proved(f);
  return { read: all.filter((p) => reviewOf(p.id, f)).length, of: all.length };
}

// ---- what waits, what is done, and how long it is ------------------------------------------------------
/** { waiting: [entry], done: [{ t, date }] }: every theorem with a proof here, once. Waiting by level, then in the order
 *  of the guide; done by date, the newest first. An unknown level stops the build. */
export function order(f = (known ??= facts()), g = guide()) {
  const levels = g.levels.map((l) => l.id), ids = new Set(proved(f).map((p) => p.id));
  for (const t of g.theorems) if (!levels.includes(t.level)) throw new Error(`lean/review-guide.json: ${t.id} needs a level (${levels.join(', ')}), not ${t.level}`);
  const all = g.theorems.filter((t) => ids.has(t.id)).sort((a, b) => levels.indexOf(a.level) - levels.indexOf(b.level)).map((t) => ({ t, date: reviewOf(t.id, f)?.date }));
  return { waiting: all.filter((x) => !x.date).map((x) => x.t), done: all.filter((x) => x.date).sort((a, b) => b.date.localeCompare(a.date)) };
}
/** How many statements need only school maths and still wait: for the call on other pages. */
export const easyOnes = () => order().waiting.filter((t) => t.level === 'school').length;

/** An estimate from the length alone, by the rule in the guide. Nobody has been timed. */
export function minutes(words, lines, r = guide().reading) {
  // In seconds times words per minute, so that an exact multiple is not rounded up by a rounding error.
  const per = 60 * r.wordsPerMinute;
  return Math.max(1, Math.ceil((words * 60 + lines * r.secondsPerLeanLine * r.wordsPerMinute) / (per * r.roundTo))) * r.roundTo;
}
export function lengthOf(t, plain, g = guide()) {
  const { claim, defs } = lean(t.id), n = (s) => s.trim().split(/\s+/).filter(Boolean).length, lines = (s) => s.split('\n').length;
  const cards = cardsOf(t, g).flatMap((c) => [c.title, bare(c.math), c.explain, c.ask, ...c.miss.flatMap((w) => [w.text, w.here])]);
  const texts = [plain, t.words, t.bridge ?? '', ...t.lines.map((l) => l[1]), ...defs.map((d) => g.definitions[d.key]), ...t.traps, ...t.weak, examples()[t.id]?.words ?? '', ...cards];
  return { words: texts.reduce((a, s) => a + n(s), 0), lines: lines(claim) + defs.reduce((a, d) => a + lines(d.body), 0) };
}

// The cards of a theorem as written, and checked. Every statement with a checked proof needs them.
const written = (t) => { const data = cardData(t.id); if (!data) throw new Error(`lean/human/${t.id}.json is missing: this statement needs its cards (openspec/changes/human-proof-cards/writing.md)`); return data; };
const cardsOf = (t, g) => { const data = written(t); return checkCards(data, { id: t.id, code: lean(t.id), pieces: t.lines.map(([c]) => c), readings: g.definitions }); };

// ---- the answer: a GitHub issue, or a text to send -----------------------------------------------------
export const TEMPLATE = 'statement-review.yml';
export const FIELDS = ['theorem', 'commit', 'hash', 'answers']; // ids in .github/ISSUE_TEMPLATE/statement-review.yml
// site/human.js looks for "Yes / no / not sure:" and for "Anything else:", and writes the reader's choices there.
const answers = (questions) => questions.map((q, i) => `${i + 1}. ${q}\nYes / no / not sure: `).join('\n\n');
// An address is short, and a statement can have twenty cards. So it holds the number and the title of each card, and the address of the
// pages. With the commit and the hashes that says which question was answered. The text to copy has the questions in full.
const titles = (t) => `The cards of ${PAGE}${t.id}/\n\n${answers(written(t).cards.map((c) => c.title))}`;
export function issueUrl(t, p, version) {
  const q = { template: TEMPLATE, title: `Statement review: ${p.title}`, theorem: `${p.title} (${t.id})`, commit: version.commit, hash: version.hashes, answers: titles(t) };
  return `${REPO}/issues/new?${Object.entries(q).map(([k, v]) => `${k}=${encodeURIComponent(v)}`).join('&')}`;
}
export const plainText = (t, p, version) => `Review of a Lean statement: ${p.title}
${PAGE}${t.id}/
Commit: ${version.commit}
Hash:
${version.hashes}

${answers(written(t).cards.map((c) => c.ask))}

Anything else:

May the public record name you, and how? (leave empty for no):
`;

// ---- the pages ----------------------------------------------------------------------------------------
// A formula keeps the marks that touch it: a browser may otherwise put the full stop after it alone on the next line.
const inline = (s) => s.split(/([(“‘[]*\$[^$]+\$[.,;:!?)\]”’-]*|`[^`]+`)/).map((x, i) => {
  if (!(i % 2)) return esc(x);
  if (x.startsWith('`')) return `<code>${esc(x.slice(1, -1))}</code>`;
  const [, before, tex, after] = x.match(/^([^$]*)\$([^$]+)\$(.*)$/s);
  return before || after ? `<span class="keep">${esc(before)}${math(tex)}${esc(after)}</span>` : math(tex);
}).join('').replace(/\*\*(.+?)\*\*/g, '<strong>$1</strong>');

// A displayed formula in parts, so that a small screen can put them below each other: always at a wide space and before an
// arrow; in a long part also at a small space, then before a relation or before words, but not after words. Never inside brackets. Joined, the parts are the formula without those spaces.
export function formulaParts(tex) {
  const tokens = tex.match(/\\[a-zA-Z]+|\\.|[\s\S]/g), RELATION = ['=', '<', '>', '\\le', '\\ge', '\\ne', '\\to', '\\notin', '\\text'];
  const length = (p) => p.filter((k) => !/^(\s|[{}_^]|\\[,;! ]|\\(left|right|[bB]ig[lr]|mathbb|text|operatorname|frac|tfrac))$/.test(k)).length;
  const cut = (list, before, space) => {
    const out = [[]];
    let depth = 0, text = false;
    list.forEach((k, i) => {
      if (!depth && space(k, i, list)) { if (out.at(-1).length) out.push([]); return; }
      if (!depth && before.includes(k) && (k === '\\text' ? length(out.at(-1)) > 4 : out.at(-1).length && !text)) out.push([]);
      if (!depth && k === '\\text' && before.includes(k)) text = true;
      if (['{', '(', '[', '\\{', '\\left', '\\bigl', '\\Bigl'].includes(k)) depth++;
      if (['}', ')', ']', '\\}', '\\right', '\\bigr', '\\Bigr'].includes(k)) depth--;
      out.at(-1).push(k);
    });
    if (depth) throw new Error(`the brackets of this formula do not match: ${tex}`);
    return out.filter((p) => p.join('').trim());
  };
  // `\ \ `, \quad and \qquad are the wide spaces. One `\ ` belongs to its part.
  const wide = (k, i, all) => k === '\\quad' || k === '\\qquad' || (k === '\\ ' && (all[i - 1] === '\\ ' || all[i + 1] === '\\ '));
  const long = (p) => length(p) > 14;
  return cut(tokens, ['\\Longrightarrow', '\\Rightarrow'], wide)
    .flatMap((p) => (long(p) ? cut(p, [], (k) => k === '\\ ') : [p]))
    .map((p) => (long(p) ? cut(p, RELATION, () => false) : [p]).map((q) => q.join('').trim()));
}
const formula = (tex) => `<div class="formula parts">${formulaParts(tex).map((group) => group.map((p, i) => `<div${i === group.length - 1 ? ' class="end"' : ''}>${math(p, true)}</div>`).join('')).join('\n')}</div>`;
const list = (items) => `<ul>${items.map((x) => `<li>${inline(x)}</li>`).join('\n')}</ul>`;
const words = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve'];
const word = (n) => words[n] ?? String(n);

// The statement and the definitions it needs, straight from the Lean files.
export function lean(id, f = (known ??= facts())) {
  const [stmt, ...defs] = filesOf(id, f);
  const src = read(`lean/${stmt}`), L = src.split('\n'), [t] = declarations(src);
  const all = new Map(defs.flatMap((file) => {
    const text = read(`lean/${file}`), lines = text.split('\n'), base = file.split('/').pop().replace('.lean', '');
    return declarations(text).map((d) => [d.name, { ...d, file, key: `${base}:${d.name}`, code: lines.slice(d.start, d.end).join('\n'), body: lines.slice(d.at, d.end).join('\n') }]);
  }));
  // named() takes a one-letter name for a variable where it looks like one. Here all of them are definitions.
  const letters = (code, self) => [...all.values()].filter((d) => d.name.length === 1 && d.name !== self && new RegExp(`(?<![\\p{L}\\p{N}_'.])${d.name}(?![\\p{L}\\p{N}_'])`, 'u').test(code));
  // The search is by names, so `.encode` of Mathlib looks like a definition of ours with that last name. A definition can use only what stands
  // before it in its file, or in a file that this one imports.
  const reach = (file, out = new Set()) => { for (const i of f.imports(file)) if (!out.has(i)) { out.add(i); reach(i, out); } return out; };
  const before = (d, self) => !self || d.file === self.file && d.at < self.at || reach(self.file).has(d.file);
  const uses = (code, self) => [...new Set([...named(code, all, self, false), ...letters(code, self)])].filter((d) => before(d, all.get(self))); // directly
  const used = new Set(), look = (code, self) => { for (const d of uses(code, self)) if (!used.has(d)) { used.add(d); look(d.body, d.name); } };
  look(L.slice(t.at, t.split).join('\n'), t.name);
  return { uses, files: [stmt, ...defs], context: L.filter((l) => /^variable /.test(l)), whole: L.slice(t.start, t.end).join('\n'),
    claim: L.slice(t.at, t.split).join('\n').replace(/\s*:=(\s*by)?\s*$/, ''), defs: [...all.values()].filter((d) => used.has(d)) };
}

/** The pieces of the guide as they stand in the Lean file, with its line breaks: without them, code after a comment reads
 *  as part of the comment. The guide only says where to cut; a piece that is not in the file stops the build. */
export function cutPieces(claim, wanted, id) {
  let at = 0;
  const out = wanted.map((w) => {
    while (/\s/.test(claim[at] ?? '')) at++;
    const from = at;
    for (const c of w.replace(/\s/g, '').split('')) {
      while (/\s/.test(claim[at] ?? '')) at++;
      if (claim[at++] !== c) throw new Error(`lean/review-guide.json: ${id}: this piece is not the next one in the statement: ${w}`);
    }
    // Take away the indentation that all lines of the piece share, and keep the rest.
    const lead = claim.slice(claim.lastIndexOf('\n', from - 1) + 1, from), L = claim.slice(from, at).split('\n');
    if (!lead.trim()) L[0] = lead + L[0];
    const deep = Math.min(...L.slice(lead.trim() ? 1 : 0).map((l) => l.search(/\S/)));
    return L.map((l, i) => (i || !lead.trim() ? l.slice(deep) : l)).join('\n');
  });
  if (claim.slice(at).trim()) throw new Error(`lean/review-guide.json: ${id}: the pieces end before the statement does`);
  return out;
}

/** What the glossary has to explain for this code: { rows, junk }. Each row of the guide carries the sign to look for,
 *  as a regular expression, which is tried on the code without comments and without the names that are only introduced. */
export function signsIn(code, g = guide()) {
  const bare = code.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const used = bare.replace(/((?:theorem|def|abbrev|structure|notation) )\S+/g, '$1').replace(/([({]|∀|∃|fun|⨆|∑|∏|∫⁻?)(\s*)(?:[\p{L}_][\p{L}\p{N}_'₀-₉]*\s+)+(?=:|∈|=>)/gu, '$1$2');
  const has = (sign) => new RegExp(sign, 'u').test(bare), applied = /(?<![\p{L}\p{N}_.'])(?!(?:theorem|def|abbrev|structure|notation|fun|with|in|by|where|extends|noncomputable|scoped)\b)\p{L}[\p{L}\p{N}_.'₀-₉]* (?!(?:with|in|by|where|extends)\b)[\p{L}\p{N}(‖]/u.test(used);
  return { rows: g.glossary.filter(([, , sign]) => (sign === 'f x' ? applied : has(sign))), junk: has(g.junkSigns) };
}

// The commit that last changed the files, so that the page stays the same until they change.
function versionOf(files, lock) {
  for (const p of files) if (createHash('sha256').update(read(`lean/${p}`)).digest('hex') !== lock[p]) throw new Error(`lean/${p} is not the locked one`);
  const commit = execFileSync('git', ['-C', ROOT, 'log', '-1', '--format=%H', '--', ...files.map((p) => `lean/${p}`)], { encoding: 'utf8' }).trim();
  return { commit, hashes: files.map((p) => `${p} ${lock[p]}`).join('\n') };
}

const HOME = '/human-needed/', SECOND = 'A second look still helps.';
const ANSWERS = `${REPO}/issues?q=is%3Aissue+in%3Atitle+%22Statement+review%22`;
const answersLink = (text) => `<a href="${ANSWERS}">${text}</a>`;
const go = (href, text, more = '') => `<a class="btn go" href="${esc(href)}"${more}>${esc(text)}</a>`;
const steps = [['', 'The claim'], ['compare/', 'Compare'], ['answer/', 'Answer']];

// One entry with everything its three pages need. The version is looked up once: it asks git.
function item(t, p, f, g) {
  const code = lean(t.id, f), n = lengthOf(t, p.plain, g), cards = cardsOf(t, g);
  return { cards, t, p: { ...p, title: t.title ?? p.title }, href: `${HOME}${t.id}/`, code, version: versionOf(code.files, f.lock), date: reviewOf(t.id, f)?.date, minutes: minutes(n.words, n.lines, g.reading) };
}

function landing(items, f, g) {
  const n = reviewCount(f), { waiting, done } = order(f, g), of = (t) => items.get(t.id), left = waiting.length;
  const byLevel = g.levels.map((l) => ({ ...l, all: waiting.filter((t) => t.level === l.id) })).filter((l) => l.all.length);
  const easy = waiting.filter((t) => t.level === 'school').length;
  const all = left ? waiting : order({ ...f, reviews: [] }, g).waiting, size = (t) => of(t).cards.length;
  const first = all.filter((t) => t.level === all[0].level).reduce((a, b) => (size(b) < size(a) ? b : a)); // the shortest of the easiest
  const q = [...items.values()].map((x) => x.cards.length), [few, many] = [Math.min(...q), Math.max(...q)], longest = [...items.values()].find((x) => x.cards.length === many).cards;
  const times = [...items.values()].map((x) => x.minutes), usual = times.find((m) => times.filter((x) => x === m).length > times.length / 2);
  const reading = usual ? `Most are about ${usual} minutes of reading.` : `They are about ${Math.min(...times)} to ${Math.max(...times)} minutes of reading.`;
  const row = (t, text) => `<li id="${esc(t.id)}"><a href="${of(t).href}">${esc(of(t).p.title)}</a> <span class="small">${text}</span></li>`;
  const people = `<p>People’s answers are public. ${answersLink('See them on GitHub')}.</p>`;
  return shell({
    title: 'Human Needed · Lean progress board', current: HOME, assets: ['/review.css', '/human.js'],
    description: left ? `${n.of} computer-checked proofs need a person to check that their statements say what we mean. You need no Lean${easy ? `, and ${word(easy)} need${easy === 1 ? 's' : ''} only school maths` : ''}.`
      : `People have read the statements of all ${n.of} computer-checked proofs. ${SECOND}`,
    body: `
<main id="main">
<h1>Human Needed</h1>
<p>This site has proofs of ${n.of} theorems: facts of mathematics that were already known. We start with known facts to test our method before trying unsolved ones. AI wrote the proofs. A computer program called Lean checked every step of them.</p>
<p>But Lean reads only its own language, so each theorem had to be translated into it. AI did most of that too. Lean cannot tell us whether a translation still says what we mean. ${left ? 'For that, we need a person.' : `For that we asked people, and somebody has now read each one. ${SECOND}`}</p>
<p class="count"><strong>${n.read} of ${n.of}</strong> have been read by a person.</p>
<p>To send your answers you need a free account on GitHub, the public website where this project is kept${g.contact ? `, or you can send them to ${esc(g.contact)}` : ''}.</p>
<p>${go(of(first).href, !left ? 'Take a second look' : first.level === 'school' ? 'Try an easy one' : 'Start with one')}</p>
<p class="small">We recommend “${esc(of(first).p.title)}” as your first: it has only ${word(size(first))} questions, and you only need to know ${esc(first.know)}.</p>

<h2>What you would do</h2>
<ol><li>Read one theorem in words.</li>
<li>Read its translation. We explain every part.</li>
<li>Answer ${few === many ? word(few) : `${word(few)} ${many - few === 1 ? 'or' : 'to'} ${word(many)}`} questions: yes, no or not sure.</li></ol>
<p><strong>What do the questions ask?</strong> Each one shows a part of the Lean text beside the same part in words, and asks if they agree. A part is one step of the statement, or one step of a definition that it uses. The last two questions are about the whole claim and its source.${few === many ? '' : ` So a short statement has ${word(few)} questions. The longest has ${word(many)}, and ${word(longest.filter((c) => c.kind === 'definition').length)} of them are about definitions.`}</p>
<p>You do not check the proof, and you do not need to know Lean. ${reading}</p>

<h2>What is waiting</h2>
${left ? `<p>Choose by what you know.</p>
${byLevel.map((l, i) => `<details class="wait"${i ? '' : ' open'}><summary><h3>${esc(l.title)}</h3> <span class="n">${l.all.length} waiting</span></summary>
<p class="small">${esc(l.text)}</p>
<ul>${l.all.map((t) => row(t, `You should know ${esc(t.know)}. About ${of(t).minutes} minutes of reading.`)).join('\n')}</ul></details>`).join('\n')}
<p><strong>None of these for you?</strong> That is fine. If you know somebody who studies or teaches mathematics, you could send them this page.${first.level === 'school' ? ' Or try the easy one and tell us where our words lost you. That helps too.' : ''}</p>` : '<p>Nothing is waiting. Thank you.</p>'}
${done.length ? `
<h2>Done</h2>
<ul class="wait">${done.map(({ t, date }) => row(t, `Read by a person on ${day(date)}.`)).join('\n')}</ul>
` : ''}${people}

<details><summary>Before you trust us</summary><ul>
<li><strong>Nothing here is new mathematics.</strong> All ${n.of} theorems were known. For nearly all of them, other people have a Lean proof of the same or a stronger result. <a href="${REPO}/blob/main/plan/prior-art.md">What we found, and where we could not look</a>.</li>
<li><strong>AI wrote the proofs, most of the translations and the explanations on these pages.</strong> The other translations come from a public collection. Any of it can be wrong.</li>
<li><strong>AI may have learnt these proofs from books.</strong> They do not show that AI can find something new.</li>
<li><strong>Everything was checked on one computer.</strong> Nobody else has told us that they repeated it.</li>
<li><strong>Lean’s check rests on a few things that it trusts:</strong> its three standard axioms, the small core program that checks each step, and the definitions in Mathlib, its public library of mathematics.</li>
<li><strong>These pages do not track you.</strong> Your choices stay in the open tab until you send them yourself. When you close the tab, they are gone.</li></ul></details>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`,
  });
}

// What the three pages of a statement share: the way back, the three steps, the name, and the end.
function stepPage(x, step, th, { title, description, heading, kicker = '', body, script = false, offer = false }) {
  const { t, p, href, date } = x;
  const read = date && step ? `<p class="note">A person read this statement on ${day(date)}. ${SECOND}</p>` : '';
  return shell({
    title: `${title}${p.title} · Human Needed`, description, current: `${href}${steps[step][0]}`,
    themed: true, style: accentStyle(th.problems[t.id]), assets: ['/review.css', ...(script ? ['/human.js'] : [])],
    body: `
<main id="main">
<p class="all"><a href="${HOME}"><span aria-hidden="true">←</span> All statements</a></p>
<nav class="walk" aria-label="Steps"><ol>${steps.map(([s, name], i) => `<li><a href="${href}${s}"${i === step ? ' aria-current="step"' : ''}>${i + 1} ${name}</a></li>`).join('')}</ol></nav>
${heading ? `<p class="kicker" id="where">${esc(p.title)}${kicker}</p>\n` : ''}<h1${script ? ` id="question" tabindex="-1" aria-describedby="where${offer ? ' offered' : ''}"` : ''}>${esc(heading ?? p.title)}</h1>
${read}${body}
</main><footer><p>You do not need the proof for this. If you are curious: <a href="/p/${esc(t.id)}/">the proof, explained</a>.</p></footer>`,
  });
}

const MANY = 10;
const long = ({ cards }) => { const d = cards.filter((c) => c.kind === 'definition').length; return cards.length > MANY ? `<p class="note"><strong>This one is long:</strong> ${cards.length} questions, ${d} of them about definitions. You may stop after any question and send what you have.</p>\n` : ''; };
const claimPage = (x, th, g, colour) => stepPage(x, 0, th, {
  title: '', description: 'Step 1 of 3. Read the claim in words. A person is needed to check that its Lean version says the same.',
  body: `<p class="note"><strong>New here?</strong> A computer program called Lean has checked a proof of this theorem. For that, the theorem was translated into Lean’s own language. ${x.date ? 'Somebody has checked that the translation says what we mean, and a second look still helps.' : 'Nobody has checked yet that the translation says what we mean.'} You can, in three short steps. You need no Lean. <a href="${HOME}">What is this about?</a></p>
<p>You should know ${esc(x.t.know)}. About ${x.minutes} minutes of reading in all, estimated from the length. Not for you? <a href="${HOME}">Choose another</a>.</p>
${long(x)}<h2>In everyday words</h2>
<div class="says"><div><p class="lead">${esc(x.p.plain)}</p>
<p>This gives you the idea. What counts is the exact claim.</p></div><div class="motif">${motif(th.problems[x.t.id])}</div></div>
<h2>The exact claim</h2>
<p class="lead">${inline(x.t.words)}</p>
<details><summary>${inline(x.t.shows ?? 'The same as a formula')}</summary>${formula(x.t.tex)}</details>
${x.t.bridge ? `<h2>How the two fit together</h2>\n<p>${inline(x.t.bridge)}</p>\n` : ''}<h2>Weak points we know of</h2>
${list(x.t.weak)}
<p>This theorem was known before. AI wrote the words on this page, so they can be wrong too.</p>
<h2>A first look at the Lean</h2>
<p>You do not need this yet. The next steps explain it where it is used.</p>
${signsFold(allCode(x), glossaryOf(g))}${definitionsFold(x, g, colour)}
<p class="on">${go(`${x.href}compare/`, 'Next: compare it with Lean')}</p>`,
});

const pieces = (rows) => `<dl class="read">${rows.map(([c, r]) => `<div><dt>${c}</dt><dd>${r}</dd></div>`).join('\n')}</dl>`;
// Lean code in a box of its own that can be reached with the keyboard, because it may scroll sideways.
const box = (colour, code, name) => colour(code).replace('<pre class="shiki">', () => `<pre class="shiki" tabindex="0" role="group" aria-label="${esc(name)}">`);

// The names that this project or its source defined, each with its reading and its Lean text.
const definitions = ({ code }, g, colour) => `<p>The statement uses ${code.defs.length === 1 ? 'one name' : `${word(code.defs.length)} names`} that Lean does not know by itself. The definitions are part of what you check.</p>
${code.defs.map((d) => `<p>${inline(g.definitions[d.key])}</p>${box(colour, d.code, `The definition of ${d.name} in Lean`)}`).join('\n')}
`;
const whole = ({ code }, colour) => `${code.context.map((c) => box(colour, c, 'The variables of the statement')).join('')}${box(colour, code.whole, 'The whole statement in Lean')}
<p>The <code>sorry</code> at the end is there on purpose: this file fixes only the claim. The proof is in another file.</p>`;

const allCode = ({ code }) => [code.claim, ...code.defs.map((d) => d.code)].join('\n');
// The signs of the guide, and those of the cards.
const glossaryOf = (g) => ({ ...g, glossary: [...g.glossary, ...common().signs] });
// The signs in this code, in a fold. `first` is the code whose signs come first. On a card no section is above the fold, so nothing in it
// is a heading.
function signsFold(code, g, { open = false, first = '', heading = true } = {}) {
  const { rows, junk } = signsIn(code, g), top = new Set(first ? signsIn(first, g).rows : []);
  return `<details class="signs"${open ? ' open' : ''}><summary>What do the signs mean?</summary>
${pieces([...rows.filter((r) => top.has(r)), ...rows.filter((r) => !top.has(r))].map((r) => r.slice(0, 2).map(inline)))}
${junk ? `${heading ? '<h3>Lean never says “undefined”</h3>' : '<p><strong>Lean never says “undefined”.</strong></p>'}${g.junk.map((s) => `<p>${inline(s)}</p>`).join('\n')}` : ''}</details>`;
}
const definitionsFold = (x, g, colour) => (x.code.defs.length ? `\n<details class="signs"><summary>${x.code.defs.length === 1 ? 'The definition' : 'The definitions'} in Lean</summary>\n${definitions(x, g, colour)}</details>` : '');

function comparePage(x, th, g, colour) {
  const { t, code, version } = x, school = t.level === 'school', cuts = cutPieces(code.claim, t.lines.map(([c]) => c), t.id);
  const signs = signsFold(allCode(x), glossaryOf(g), { open: school });
  const lines = pieces(t.lines.map(([, r], i) => [`<code>${esc(cuts[i])}</code>`, inline(r)]));
  return stepPage(x, 1, th, {
    title: 'Compare: ', description: 'Step 2 of 3. The Lean statement, piece by piece, beside the claim in words.', heading: 'Does the Lean say the same?',
    body: `<p class="note"><strong>The exact claim.</strong> ${inline(t.words)}</p>
<h2>Piece by piece</h2>
<p>This is the whole Lean statement, cut into pieces. After each piece comes what we think it says. AI wrote these explanations, so they can be wrong. “What do the signs mean?” below lets you check them.</p>
${school ? `${signs}\n${lines}` : `${lines}\n${signs}`}
${code.defs.length ? `<h2>Names defined for this statement</h2>\n<p>The questions in step 3 show these again, piece by piece.</p>${definitionsFold(x, g, colour)}\n` : ''}${t.traps.length ? `<h2>Easy to miss</h2>\n${list(t.traps)}\n` : ''}<details><summary>The exact text, for people who read Lean</summary>
${whole(x, colour)}
<p>Files: ${code.files.map((f) => fileLink(f, version)).join(', ')}. Everything else comes from Mathlib, Lean’s public library of mathematics.</p></details>
<p class="on">${go(`${x.href}answer/`, `Next: ${x.cards.length} questions`)} <a href="${x.href}">Back: the claim</a></p>`,
  });
}
const fileLink = (file, version) => `<a href="${REPO}/blob/${version.commit}/lean/${file}">${esc(file.split('/').pop())}</a>`;

// [data-js] is shown and [data-nojs] hidden when site/human.js runs. The fields stand in no form: the page itself sends nothing.
// How to send the answers. site/human.js writes them into the link and into the text to copy.
const sendPart = ({ t, p, code, version }, g, f) => `<h2>Send your answers</h2>
<p><span data-js hidden>The button opens GitHub in a new tab with your answers filled in.</span><span data-nojs>The button opens GitHub in a new tab, with the questions filled in. Write your answers there.</span> <strong>What you send is public, with your GitHub name.</strong> Nothing is sent until you press GitHub’s own button.</p>
<p id="cut" class="note" role="status" hidden></p>
<div class="send">${go(issueUrl(t, p, version), 'Answer on GitHub (new tab)', ' id="github" target="_blank" rel="noopener"')}
<details><summary>No GitHub account?</summary>
<p>${g.contact ? `Copy this text and send it to ${esc(g.contact)}, or to the person who gave you the link to this page.` : 'Copy this text and send it to the person who gave you the link to this page. If nobody did, GitHub is the only way to reach us for now. We are sorry about that.'} <span data-js hidden>Your answers are already in it.</span><span data-nojs>Write your answers in before you send it.</span></p>
<p data-js hidden><button type="button" class="btn" id="copy">Copy the text</button> <span id="copied" role="status"></span></p>
<pre class="plain take" id="take" tabindex="0" role="group" aria-label="The questions as plain text">${esc(plainText(t, p, version))}</pre></details></div>
<p><a class="sent" href="${HOME}thanks/">I have sent it</a></p>
<p class="small">Your answer counts for this exact text only: ${code.files.map((file) => `${fileLink(file, version)}, fingerprint <code title="${f.lock[file]}">${f.lock[file].slice(0, 12)}…</code>`).join('; ')}. If the text changes, it needs a new reader.</p>`;

// ---- the cards ----------------------------------------------------------------------------------------
const cardHref = (x, n) => (n > x.cards.length ? `${x.href}send/` : `${x.href}answer/${n > 1 ? `${n}/` : ''}`);
// The choices are kept for these questions about these files: another text or another question is another key.
const cardKey = (x) => createHash('sha256').update(plainText(x.t, x.p, x.version)).digest('hex').slice(0, 16);
/** A warning, just above the question. The level is a word and a sign, not only a colour. */
export const warning = (w) => `<div class="miss ${w.level}"><p><strong>${LEVELS[w.level]}:</strong> <code>${esc(w.words)}</code></p><p>${inline(w.text)}</p><p>${inline(w.here)}</p></div>`;

/** One card. Everything that the question needs is on it, in this order: the two texts, how to read the marked part, the definitions
 *  it uses, a picture, what is closed, the warnings, the question. */
function cardPage(x, c, th, g, colour, same) {
  const { t, p, code } = x, next = cardHref(x, c.n + 1), last = c.n === c.of, source = c.kind === 'source';
  const definition = (d) => `<p>${inline(g.definitions[d.key])}</p>${box(colour, d.body, `The definition of ${d.name} in Lean`)}`;
  const name = c.lean.from === 'statement' ? 'The statement in Lean' : `The definition of ${c.lean.from} in Lean`, marked = (label) => markLean(box(colour, c.text, label), c.text, c.found);
  const short = around(marked(`${name}, ${c.found.length ? 'the lines around the marks' : 'its beginning'}`), c.text, c.found), full = marked(name);
  const lean = short ? `${short}\n<details class="full"><summary>Show all ${c.text.trimEnd().split('\n').length} lines</summary>${full}</details>` : full;
  // On the last card the definitions are closed: each was asked about before.
  const [near, folded] = source ? [[], [...c.uses, ...c.deeper]] : [c.uses, c.deeper];
  const signs = signsFold([c.text, ...[...c.uses, ...c.deeper].map((d) => d.body)].join('\n'), glossaryOf(g), { first: c.found.map(([a, b]) => c.text.slice(a, b)).join('\n'), heading: false });
  return stepPage(x, 2, th, {
    title: `${c.title}: `, description: `Question ${c.n} of ${c.of}. ${c.ask.replace(/`/g, '')}`, heading: c.title, script: true, offer: !!same, kicker: `. <strong>Question ${c.n} of ${c.of}</strong>, ${KINDS[c.kind]}`,
    body: `<div class="far" aria-hidden="true"><i style="width:${Math.round((100 * c.n) / c.of)}%"></i></div>
${same ? `<div id="offer" class="note" hidden><p id="offered"></p>
<p class="small">The definition, the words and the question are the same.</p>
<div class="two"><button type="button" class="btn" value="keep">Keep my answer</button><button type="button" class="btn" value="again">Look again</button></div></div>
` : ''}<p class="does">${source ? 'This theorem …' : 'Does this …'}</p>
<div class="side"><p class="cap">${source ? 'In words' : 'In mathematics'}</p><p>${markMath(c.math, inline)}</p></div>
<p class="does">${source ? '… and its Lean. Where do they come from?' : '… mean this?'}</p>
<div class="side"><p class="cap">In Lean, ${c.lean.from === 'statement' ? 'the claim' : `the definition of <code>${esc(c.lean.from)}</code>`}</p>${lean}</div>
<p>${c.kind === 'definition' || c.kind === 'piece' ? '<strong>How to read the marked part.</strong> ' : ''}${inline(c.explain)}</p>
${source && p.sourceUrl ? `<p><a href="${esc(p.sourceUrl)}">${p.sourceUrl.startsWith(`${REPO}/`) ? 'Our Lean file with this statement' : 'The Lean file in that collection'}</a></p>\n` : ''}${near.length ? `<div class="uses"><p class="cap">Defined for this theorem</p>${near.map((d) => `<p class="name"><code>${esc(d.name)}</code></p>${definition(d)}`).join('\n')}</div>\n` : ''}${c.pic}
${folded.map((d) => `<details class="signs"><summary>The definition of <code>${esc(d.name)}</code></summary>${definition(d)}</details>`).join('\n')}
${c.kind === 'whole' || source ? '' : `<details class="signs"><summary>The whole claim in words</summary><p>${inline(t.words)}</p></details>\n`}${signs}
${c.kind === 'whole' ? exampleNote(t.id, [code.claim, ...code.defs.map((d) => d.body)].join('\n')) : ''}
${c.miss.map(warning).join('\n')}
<section class="ask"><h2>${inline(c.ask)}</h2>
${c.unsure ? `<p>${inline(c.unsure)}</p>\n` : ''}<div id="card" data-js hidden data-key="${cardKey(x)}" data-n="${c.n}" data-next="${esc(next)}"${same ? ` data-same="${same}" data-id="${esc(t.id)}" data-title="${esc(p.title)}"` : ''}>
<p id="said" class="note" hidden></p>
<div class="more"><label for="line">Is something wrong or unclear? (optional, one line)</label><input id="line" type="text" maxlength="300" autocomplete="off"></div>
<div class="three"><button type="button" class="btn" value="Yes">${source ? 'Yes' : 'Yes, the same'}</button><button type="button" class="btn" value="No">No</button><button type="button" class="btn" value="Not sure">Not sure</button></div>
<p class="small">Each answer helps, and each one leads on. Nothing is sent yet.</p></div>
<div data-nojs><p>Yes, no or not sure? Each answer helps. Please note yours: you write all of them down at the end.</p>
<p>${go(next, last ? 'Go on: send your answers' : 'Next question')}</p></div></section>
<p class="on"><a href="${c.n > 1 ? cardHref(x, c.n - 1) : `${x.href}compare/`}">Back${c.n > 1 ? '' : ': compare'}</a> <a href="${cardHref(x, c.of + 1)}">Stop here and send what I have</a></p>`,
  });
}

// What the reader sees of a card about a definition, as one fingerprint. Two statements with the same one ask the same thing.
const seen = (c, g) => (c.kind !== 'definition' || c.lean.from === 'statement' ? null : createHash('sha256').update(JSON.stringify([c.lean, c.text, c.title, c.math, c.explain, c.pic, c.miss, c.ask, c.unsure,
  ...[c.uses, c.deeper].map((l) => l.map((d) => [d.name, d.body, g.definitions[d.key]]))])).digest('hex').slice(0, 12));

/** The end of the walk: every answer with a way back to its card, and how to send them. */
const sendPage = (x, th, g, f) => stepPage(x, 2, th, {
  title: 'Send: ', description: 'The end of step 3. Look at your answers and send them.', heading: 'Your answers', script: true,
  body: `<p>${upper(word(x.cards.length))} questions. You may leave some out. Choose a question to see it again<span data-js hidden> or to change your answer</span>.</p>
<div id="answers" data-key="${cardKey(x)}">
<ol class="given">${x.cards.map((c) => `<li><a href="${cardHref(x, c.n)}">${esc(c.title)}</a><span data-js hidden data-n="${c.n}"></span></li>`).join('\n')}</ol>
<div class="more" data-js hidden><label for="more">Anything to add? (optional)</label><textarea id="more" rows="4"></textarea></div>
</div>

${sendPart(x, g, f)}
<p><a href="${cardHref(x, x.cards.length)}">Back: the last question</a></p>`,
});
const upper = (s) => s[0].toUpperCase() + s.slice(1);

function thanksPage() {
  const pic = picture('review', '(min-width:50rem) 48rem, 100vw');
  return shell({
    title: 'Thank you · Human Needed', description: 'What happens with your answers.', current: `${HOME}thanks/`, assets: ['/review.css', '/human.js'],
    body: `
<main id="main">
<p class="all"><a href="${HOME}"><span aria-hidden="true">←</span> All statements</a></p>
${pic ? `<figure class="scene">${pic}</figure>` : ''}
<h1 id="thanks">Thank you</h1>
<p>If you have pressed GitHub’s button, your answers are there. This page cannot see whether you did.</p>
<h2>What happens now</h2>
<ol><li>A person of this project reads your answers.</li>
<li>If something is wrong, we correct the words or the translation. A changed translation needs a new proof, and a new reader.</li>
<li>If all is well, that person records it by hand, and the theorem moves to “Done” with the date.</li></ol>
<p>One yes does not prove that a translation is right. It means that one more person has looked. No program can do that for us.</p>
<p data-js hidden>Your answers about definitions stay in this tab. If another statement uses the same one, we offer you your answer there. <button type="button" class="btn" id="forget">Forget them</button> <span id="forgotten" role="status"></span></p>
<p class="on">${go(HOME, 'Choose another one')} ${answersLink('See all answers on GitHub')}</p>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`,
  });
}

/** [[path, html]]: the landing page, for each statement with a checked proof the claim, the comparison, one page for
 *  each card and one to send, and the thanks.
 *  `f` and `g` can be given to see the pages with other reviews or another guide. */
export function humanPages(colour, f = (known ??= facts()), g = guide()) {
  const th = themes(), all = proved(f);
  const missing = all.filter((p) => !g.theorems.some((t) => t.id === p.id));
  if (missing.length) throw new Error(`lean/review-guide.json: no entry for ${missing.map((p) => p.id).join(', ')}`);
  checkAll(g.theorems.map((t) => t.id));
  const items = new Map(g.theorems.flatMap((t) => { const p = all.find((q) => q.id === t.id); return p ? [[t.id, item(t, p, f, g)]] : []; }));
  const at = (path, html) => [`site${path}index.html`, html], times = new Map();
  for (const x of items.values()) for (const c of x.cards) { c.seen = seen(c, g); times.set(c.seen, (times.get(c.seen) ?? 0) + 1); }
  const same = (c) => (c.seen && times.get(c.seen) > 1 ? c.seen : null);
  return [at(HOME, landing(items, f, g)), at(`${HOME}thanks/`, thanksPage()),
    ...[...items.values()].flatMap((x) => [at(x.href, claimPage(x, th, g, colour)), at(`${x.href}compare/`, comparePage(x, th, g, colour)), 
      ...x.cards.map((c) => at(cardHref(x, c.n), cardPage(x, c, th, g, colour, same(c)))), at(`${x.href}send/`, sendPage(x, th, g, f))])];
}
