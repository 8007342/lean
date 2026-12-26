// node --test scripts/     The pages /human-needed/ as generated (run `node scripts/build-pages.mjs` first), and their texts.
import assert from 'node:assert/strict';
import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import vm from 'node:vm';
import { reviewBadge, reviewCount, reviewOf, filesOf, guide, lean, issueUrl, plainText, order, minutes, lengthOf, facts, humanPages, signsIn, formulaParts, TEMPLATE, FIELDS } from './site-review.mjs';
import { ROOT, esc, read, set, themes, programme } from './site-lib.mjs';
import { cardData } from './human-cards.mjs';

const g = guide();
const problems = JSON.parse(read('assets/problems.json')).problems;
const proved = problems.filter((p) => p.check?.level === 'kernel-checked');
const files = (dir) => readdirSync(join(ROOT, dir)).flatMap((x) => (statSync(join(ROOT, dir, x)).isDirectory() ? files(`${dir}/${x}`) : [`${dir}/${x}`]));
const main = (html) => html.match(/<main[\s\S]*<\/main>/)[0];
const at = (path) => main(read(`site/human-needed/${path}index.html`));
const plain = (html) => html.replace(/<annotation[\s\S]*?<\/annotation>/g, ' ').replace(/<[^>]+>/g, ' ').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\s+/g, ' ').trim();
const count = (html) => plain(html).split(' ').filter((w) => /[\p{L}\p{N}]/u.test(w)).length;
const closed = (html) => { let s = html, b; do { b = s; s = s.replace(/<details(?![^>]* open)[^>]*><summary>((?:(?!<details)[\s\S])*?)<\/summary>(?:(?!<details)[\s\S])*?<\/details>/g, '$1'); } while (s !== b); return s; }; // what is seen before anything is opened
// The theorems whose step 3 is a walk through cards (human-cards.test.mjs), and the others with all questions on one page.
const cardsOf = (id) => cardData(id)?.cards.length ?? 0, onePage = g.theorems.filter((t) => !cardsOf(t.id));
// Two of those others, for the tests of what site/human.js does with all questions on one page.
const old = (i) => { assert.ok(onePage[i], `only ${onePage.length} statements still have all questions on one page. If none should be left, remove that form: answerPage in scripts/site-review.mjs, the "chosen" part of site/human.js, and the tests that call old()`); return onePage[i].id; };
const steps = (id) => ['', 'compare/', 'answer/', ...Array.from({ length: Math.max(0, cardsOf(id) - 1) }, (_, i) => `answer/${i + 2}/`), ...(cardsOf(id) ? ['send/'] : [])];
const front = at(''), all = files('site/human-needed');
const S = 'LeanBoard/Statements/', D = 'LeanBoard/Defs/D.lean';
const fake = (reviews) => ({
  modules: { a: 'A', b: 'B', c: 'C' }, reviews,
  problems: [{ id: 'a', check: { level: 'kernel-checked' } }, { id: 'b', check: { level: 'kernel-checked' } }, { id: 'c', check: { level: 'stale' } }],
  lock: { [`${S}A.lean`]: '1', [`${S}B.lean`]: '2', [`${S}C.lean`]: '3', [D]: '4' }, imports: (f) => (f.endsWith('B.lean') ? [D] : []),
});

test('every theorem with a proof here has an entry, and nothing else', () => {
  assert.deepEqual(g.theorems.map((t) => t.id).sort(), proved.map((p) => p.id).sort());
});
test('the pieces of each statement, joined, are the whole statement', () => {
  const flat = (s) => s.replace(/\s+/g, '');
  for (const t of g.theorems) assert.equal(flat(t.lines.map(([c]) => c).join('')), flat(lean(t.id).claim), t.id);
});
test('every definition that a statement uses has a reading, and no reading is left over', () => {
  const used = new Set(g.theorems.flatMap((t) => lean(t.id).defs.map((d) => d.key)));
  assert.deepEqual([...used].sort(), Object.keys(g.definitions).sort());
});
test('every entry has weaknesses and three to six questions', () => {
  for (const t of g.theorems) {
    assert.ok(t.weak.length >= 1 && t.words && t.tex && t.subject && t.know, t.id);
    assert.ok(t.questions.length >= 3 && t.questions.length <= 6, t.id);
    for (const q of t.questions) { assert.match(q, /\?$/); assert.doesNotMatch(q, /[$`*]/, 'questions are plain text'); }
  }
});
test('every entry has a level that the guide knows, and no question speaks of one page', () => {
  for (const t of g.theorems) {
    assert.ok(g.levels.some((l) => l.id === t.level), t.id);
    for (const k of ['bridge', 'title']) if (k in t) assert.ok(t[k].trim(), `${t.id}: ${k}`);
    for (const q of t.questions) assert.doesNotMatch(q, /this page|on the page|Yes \/ no/, t.id);
  }
  assert.ok(g.contact === null || g.contact.trim());
  assert.throws(() => order(facts(), { ...g, theorems: [{ id: 'xy', level: 'hard' }] }), /xy needs a level/);
});
test('the minutes follow the rule in the guide', () => {
  assert.equal(minutes(377, 7), 10);
  assert.equal(minutes(500, 0), 5);
  assert.equal(minutes(501, 0), 10);
  assert.equal(minutes(0, 0), 5);
});
test('waiting goes by level and then the order of the guide, done by date', () => {
  const guideOf = { levels: g.levels, theorems: [{ id: 'b', level: 'degree' }, { id: 'a', level: 'school' }, { id: 'c', level: 'school' }] };
  const a = (sha256, date) => ({ file: `${S}A.lean`, sha256, by: 'x', date }), b = { file: `${S}B.lean`, sha256: '2', by: 'x', date: '2026-12-26', defs: { [D]: '4' } };
  const o = (reviews) => { const x = order(fake(reviews), guideOf); return [x.waiting.map((t) => t.id).join(), x.done.map((d) => `${d.t.id} ${d.date}`).join()]; };
  assert.deepEqual(o([]), ['a,b', '']);
  assert.deepEqual(o([a('1', '2026-12-25')]), ['b', 'a 2026-12-25']);
  assert.deepEqual(o([a('old', '2026-12-25')]), ['a,b', '']);
  assert.deepEqual(o([a('1', '2026-12-25'), b]), ['', 'b 2026-12-26,a 2026-12-25']);
});
test('a review also counts on the definitions that a file of definitions imports', () => {
  const E = 'LeanBoard/Defs/E.lean', deep = (defs) => ({ ...fake([{ file: `${S}B.lean`, sha256: '2', by: 'x', date: '2026-12-26', defs }]),
    lock: { ...fake([]).lock, [E]: '5' }, imports: (f) => (f.endsWith('B.lean') ? [D] : f === D ? [E] : f === E ? [D] : []) });
  assert.deepEqual(filesOf('b', deep({})), [`${S}B.lean`, D, E]);
  assert.throws(() => reviewOf('b', deep({ [D]: '4' })), /E\.lean/);
  assert.equal(reviewOf('b', deep({ [D]: '4', [E]: 'old' })), null);
  assert.ok(reviewOf('b', deep({ [D]: '4', [E]: '5' })));
  assert.ok(filesOf('ns-enstrophy-plane', facts()).includes('LeanBoard/Defs/ClayNavierStokes.lean'));
  assert.ok(lean('ns-enstrophy-plane').defs.some((d) => d.key.startsWith('ClayNavierStokes:')));
});
test('the count on the landing page is the count in lean/reviews.json', () => {
  const n = reviewCount();
  assert.ok(front.includes(`<strong>${n.read} of ${n.of}</strong> have been read by a person.`));
  assert.equal(n.of, proved.length);
});
test('a review counts only for the locked statement and the locked definitions', () => {
  const a = (sha256) => ({ file: `${S}A.lean`, sha256, by: 'x', date: '2026-12-24' });
  const b = (defs) => ({ file: `${S}B.lean`, sha256: '2', by: 'x', date: '2026-12-24', defs });
  assert.deepEqual(reviewCount(fake([])), { read: 0, of: 2 });
  assert.deepEqual(reviewCount(fake([a('1')])), { read: 1, of: 2 });
  assert.equal(reviewOf('a', fake([a('old')])), null);
  assert.equal(reviewOf('b', fake([b({ [D]: 'old' })])), null);
  assert.ok(reviewOf('b', fake([b({ [D]: '4' })])));
  assert.throws(() => reviewOf('b', fake([b()])), /must also give the hash/);
  assert.match(reviewBadge('a', fake([])), /href="\/human-needed\/a\/">Human Needed: not read yet</);
  assert.match(reviewBadge('a', fake([a('1')])), />Statement read by a person on [^<]*2026</);
  assert.equal(reviewBadge('c', fake([])), '', 'no mark without a checked proof');
});
test('there are three pages for each statement, more with cards, one landing page and one of thanks', () => {
  const want = ['', 'thanks/', ...proved.flatMap((p) => steps(p.id).map((s) => `${p.id}/${s}`))].map((x) => `site/human-needed/${x}index.html`);
  assert.deepEqual([...all].sort(), want.sort());
});
test('each page has one primary button, one h1, no skipped heading, no jumps and no form', () => {
  for (const f of all) {
    const html = read(f), m = main(html);
    assert.equal(m.match(/class="btn go"/g)?.length, 1, f);
    assert.doesNotMatch(m, /href="#|href="\/human-needed\/[^"]*#/, f);
    assert.doesNotMatch(m, /<form\b|mailto:|✓|breakthrough/i, f);
    const h = [...m.matchAll(/<h(\d)/g)].map((x) => Number(x[1]));
    assert.equal(h.filter((x) => x === 1).length, 1, f); assert.equal(h[0], 1, f);
    h.forEach((x, i) => assert.ok(!i || x <= h[i - 1] + 1, `${f}: h${h[i - 1]} then h${x}`));
    assert.ok(Buffer.byteLength(html) < 80 * 1024, f);
    // Fields are on step 3 only, and only inside parts that stay hidden without the script.
    const bare = /\/(answer|send)\//.test(f) ? m.replace(/<div (class="(choices|more)"|id="card") data-js hidden[^>]*>[\s\S]*?<\/div>/g, '') : m;
    assert.doesNotMatch(bare, /<(input|textarea|select)\b/, f);
  }
});
test('the script sends nothing, and keeps choices in the open tab only', () => {
  const js = read('site/human.js');
  assert.doesNotMatch(js, /fetch|XMLHttp|sendBeacon|WebSocket|localStorage|cookie|indexedDB|history\.|submit|new Image|\.src\b/);
  assert.ok(Buffer.byteLength(js) < 6144); // was 4 KB before the cards: design.md, section 2, of human-proof-cards
  assert.ok(statSync(join(ROOT, 'site/site.js')).size < 10240);
});
test('the pages of a statement show the way: all statements, three steps, the name', () => {
  for (const t of g.theorems) for (const [j, s] of steps(t.id).entries()) {
    const i = Math.min(j, 2);
    const m = at(`${t.id}/${s}`);
    assert.match(m, /<a href="\/human-needed\/"><span aria-hidden="true">←<\/span> All statements<\/a>/);
    const walk = [...m.match(/<nav class="walk"[\s\S]*?<\/nav>/)[0].matchAll(/<a href="([^"]+)"( aria-current="step")?>/g)];
    assert.deepEqual(walk.map((x) => x[1]), ['', 'compare/', 'answer/'].map((x) => `/human-needed/${t.id}/${x}`));
    assert.deepEqual(walk.map((x) => Boolean(x[2])), [0, 1, 2].map((x) => x === i));
    assert.ok(m.includes(esc(t.title ?? proved.find((p) => p.id === t.id).title)), t.id);
  }
});
test('the landing page is short, honest, and lists every statement once', () => {
  assert.ok(count(front.slice(0, front.indexOf('have been read by a person.'))) <= 120, 'introduction, to the count');
  const seen = plain(closed(front)), before = plain(front.slice(0, front.indexOf('class="btn go"')));
  assert.doesNotMatch(seen, /We start with known facts.*Nothing here is new mathematics/, 'the closed parts are left out');
  if (!reviewCount().read) assert.ok(count(closed(front)) <= 400, `${count(closed(front))} words`);
  for (const s of ['already known', 'We start with known facts to test our method', 'AI wrote the proofs', 'Lean cannot tell us whether a translation still says what we mean', 'free account on GitHub']) assert.ok(before.includes(s), s);
  assert.match(plain(front), /Nothing here is new mathematics\./); assert.match(plain(front), /These pages do not track you\. Your choices stay in the open tab until you send them yourself\. When you close the tab, they are gone\./);
  for (const p of proved) { assert.equal(front.split(` id="${p.id}"><a href="/human-needed/${p.id}/">`).length - 1, 1, p.id); }
  assert.equal(front.match(/<li id="/g).length, proved.length);
  assert.ok(front.match(/<details class="wait" open>/g).length === 1 && front.indexOf('class="wait" open') < front.indexOf('class="wait">'));
  assert.match(front, /issues\?q=is%3Aissue[^"]*">See them on GitHub/);
  const [first] = order().waiting;
  if (first?.level === 'school') assert.ok(front.includes(`<a class="btn go" href="/human-needed/${first.id}/">Try an easy one</a>`));
});
test('the landing page with some statements read, and with all', () => {
  const real = facts(), review = (p) => { const [file, ...defs] = lean(p.id).files; return { file, sha256: real.lock[file], by: 'x', date: '2026-12-26', defs: Object.fromEntries(defs.map((d) => [d, real.lock[d]])) }; };
  const make = (reviews) => { const f = { ...real, reviews }; set({ problems, themes: themes(), programme: programme(), counts: {}, pages: ['/human-needed/'], human: reviewCount(f) }); return Object.fromEntries(humanPages((c) => `<pre class="shiki">${esc(c)}</pre>`, f)); };
  const L = 'site/human-needed/index.html', ex = 'example-exists-prime-ge', one = make([review({ id: ex })]), every = make(proved.map(review)), none = make([]);
  assert.doesNotMatch(none[L], /<h2>Done|Nothing yet/);
  assert.match(one[L], /<h2>Done<\/h2>\n<ul class="wait"><li id="example-exists-prime-ge">.*?Read by a person on 26 December 2026\./);
  assert.equal(one[L].split(` id="${ex}"`).length - 1, 1); assert.match(one[L], new RegExp(`${proved.length - 1} waiting for a reader`));
  assert.match(one[`site/human-needed/${ex}/index.html`], /Somebody has checked that the translation/); assert.match(one[`site/human-needed/${ex}/compare/index.html`], /A person read this statement on 26 December 2026\./);
  assert.match(every[L], /Nothing is waiting\. Thank you\./); assert.match(every[L], />Take a second look</); assert.match(every[L], new RegExp(`all ${proved.length} read`));
  assert.match(every[L], new RegExp(`btn go" href="/human-needed/${ex}/"`)); assert.doesNotMatch(every[L], /<details class="wait"/);
});
test('every number of minutes is an estimate, and the computed one', () => {
  const want = Object.fromEntries(proved.map((p) => { const n = lengthOf(g.theorems.find((t) => t.id === p.id), p.plain); return [p.id, minutes(n.words, n.lines)]; }));
  for (const f of all) for (const s of plain(main(read(f))).split(/(?<=[.?!]) /)) if (/\d+ minutes?\b/.test(s)) assert.match(s, /\babout \d+ (to \d+ )?minutes of reading/i, `${f}: ${s}`);
  for (const [id, m] of Object.entries(want)) {
    assert.ok(plain(at(`${id}/`)).includes(`About ${m} minutes of reading in all, estimated from the length.`), id);
    assert.match(front, new RegExp(`id="${id}">.*About ${m} minutes of reading\\.`), id);
  }
});
test('step 2 shows every piece, definition and trap without opening anything, and the signs first for beginners', () => {
  for (const t of g.theorems) {
    const m = at(`${t.id}/compare/`), open = closed(m), school = t.level === 'school', signs = m.indexOf('<details class="signs"'), row = '<dt><code>theorem ' + lean(t.id).claim.match(/^theorem (\S+)/)[1];
    assert.equal(shown(open).length, t.lines.length, t.id); assert.ok(shown(open).every((c) => m.includes(`<dt><code>${esc(c)}</code></dt>`)), t.id);
    const { defs } = lean(t.id);
    // With cards the definitions are closed here, because the cards ask about them one by one.
    assert.equal(((cardsOf(t.id) ? m : open).match(/aria-label="The definition of /g) ?? []).length, defs.length, t.id);
    if (t.traps.length) assert.equal(open.split('<h2>Easy to miss</h2>')[1].match(/^\n<ul>[\s\S]*?<\/ul>/)[0].split('<li>').length - 1, t.traps.length, t.id);
    assert.ok(signs > 0); assert.equal(m.startsWith('<details class="signs" open>', signs), school, t.id); assert.equal(signs < m.indexOf(row), school, t.id);
  }
});
// The pieces of step 2 as a reader sees them: the text of each <code>, line breaks included.
const text = (html) => html.replace(/<[^>]+>/g, '').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&');
function shown(m) { return [...m.replace(/<details class="signs"[\s\S]*?<\/details>/, '').matchAll(/<dt><code>([\s\S]*?)<\/code><\/dt>/g)].map((x) => text(x[1])); }
test('the pieces keep every line break of the Lean file', () => {
  assert.match(read('site/review.css'), /\.read dt code\{white-space:pre-wrap\}/, 'a browser shows the breaks only with this');
  const lines = (s) => s.trim().split('\n').map((l) => l.trim());
  for (const t of g.theorems) {
    let rest = lines(lean(t.id).claim).join('\n');
    for (const c of shown(at(`${t.id}/compare/`))) {
      const p = lines(c).join('\n');
      assert.ok(rest.startsWith(p), `${t.id}: ${p}`);
      assert.doesNotMatch(p, /--.*[∀∃]/, `${t.id}: code in a comment`);
      rest = rest.slice(p.length).trimStart();
    }
    assert.equal(rest, '', t.id);
  }
});
test('the list of signs has only those that occur', () => {
  const list = (id) => at(`${id}/compare/`).match(/<details class="signs"[\s\S]*?<\/details>/)[0];
  const rows = (id) => [...list(id).matchAll(/<dt>([\s\S]*?)<\/dt>/g)].map((x) => text(x[1]).split(/[ ,…]/).slice(0, 3).join(' '));
  assert.deepEqual(rows('example-exists-prime-ge'), ['theorem name (x', 'x : ℝ', '∀ x ', 'A ∧ B', 'p.Prime', 'a ≤ b']);
  assert.deepEqual(rows('fermat-right-triangle'), ['theorem name (x', 'x : ℝ', '{x y :', 'a ≠ b', 'x ^ 4']);
  assert.deepEqual(rows('loomis-whitney').filter((r) => /→/.test(r) || r === 'f : ℝ'), ['f : ℝ']);
  assert.doesNotMatch(list('example-exists-prime-ge'), /undefined/); assert.match(list('mertens-first'), /Lean never says “undefined”/);
  const seen = (code) => signsIn(code).rows.map((r) => r[0].replace(/`/g, ''));
  assert.deepEqual(seen('theorem t (a b : ℕ) (h : a = b) : b = a -- ∀ x ∧ y'), ['theorem name (x : ℝ) (h : 0 < x) : claim', 'x : ℝ']);
  assert.ok(seen('theorem t (f : ℕ → ℕ) : f 0 = 0').includes('f x'));
  const first = (r) => r[0].replace(/`/g, '').split(/[ ,…]/).slice(0, 3).join(' '), all = new Set(g.theorems.flatMap((t) => rows(t.id))); assert.ok(g.glossary.every((r) => all.has(first(r))), 'every row is used somewhere');
});
test('the formula is called the same only where it is, and keeps all its parts', () => {
  const flat = (s) => s.replace(/\\q?quad|\\ |\s/g, '');
  for (const t of g.theorems) {
    const m = at(`${t.id}/`);
    if (!t.shows) assert.ok(m.includes('<summary>The same as a formula</summary>'), t.id); else assert.ok(!m.includes('<summary>The same as a formula</summary>'), t.id);
    assert.equal(flat(formulaParts(t.tex).flat().join('')), flat(t.tex), t.id);
  }
  assert.match(at('ns-clay-definitions/'), /<summary>The equations behind the word “solution”<\/summary>/);
  assert.deepEqual(formulaParts('a = b \\Longrightarrow c,\\quad (x \\ \\ y)'), [['a = b'], ['\\Longrightarrow c,'], ['(x \\ \\ y)']]);
});
test('a mark after a formula cannot stand alone on a line', () => {
  for (const f of all) assert.doesNotMatch(main(read(f)), /<\/math>[.,;:!?)\]”’-](?![^<]*<\/span>)/, f);
});
test('steps 1 and 2 have the signs and the definitions in folds', () => {
  for (const t of g.theorems) {
    const m = at(`${t.id}/`), defs = lean(t.id).defs.length;
    assert.match(m, /<details class="signs"><summary>What do the signs mean\?<\/summary>/); assert.equal(closed(m).includes('aria-label="The definition of '), false);
    assert.equal((m.match(/aria-label="The definition of /g) ?? []).length, defs, t.id);
  }
});
test('step 3 shows again the definitions of step 2', () => {
  for (const t of onePage) {
    const boxes = (m) => m.match(/<pre class="shiki"[^>]*aria-label="The definition of [\s\S]*?<\/pre>/g) ?? [], again = at(`${t.id}/answer/`).match(/<summary>See the claim and the Lean again<\/summary>[\s\S]*?<\/details>/)[0];
    assert.deepEqual(boxes(again), boxes(at(`${t.id}/compare/`)), t.id); assert.equal(boxes(again).length, lean(t.id).defs.length, t.id);
  }
});
test('the colours of Lean code can be read on both grounds, light and dark', () => {
  const css = read('site/site.css'), light = (h) => [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16) / 255).map((v) => (v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4)).reduce((a, v, i) => a + v * [0.2126, 0.7152, 0.0722][i], 0);
  const ratio = (a, b) => { const [x, y] = [light(a), light(b)].sort((p, q) => q - p); return (x + 0.05) / (y + 0.05); };
  const grounds = [...css.matchAll(/--bg:(#\w+);.*?--wash:(#\w+)/g)].slice(0, 2).map((m) => m.slice(1).map((c) => (c.length === 4 ? `#${[...c.slice(1)].map((x) => x + x).join('')}` : c)));
  const inks = [...css.matchAll(/\.shiki\{(--c0[^}]*)\}/g)].map((m) => [...m[1].matchAll(/--c\d:(#\w{6})/g)].map((x) => x[1]));
  assert.deepEqual([grounds.length, inks.length, inks[0].length, inks[1].length], [2, 2, 7, 7]);
  grounds.forEach((two, i) => { for (const b of two) for (const c of inks[i]) assert.ok(ratio(c, b) >= 4.5, `${c} on ${b}: ${ratio(c, b).toFixed(2)}`); });
});
const urlOf = (t) => new URL(at(`${t.id}/answer/`).match(/href="(https:\/\/github\.com\/8007342\/lean\/issues\/new\?[^"]+)"/)[1].replace(/&amp;/g, '&'));
test('the link to a new issue fills in fields that the template has, and stays short enough', () => {
  const ids = [...read(`.github/ISSUE_TEMPLATE/${TEMPLATE}`).matchAll(/^ {4}id: (\w+)$/gm)].map((m) => m[1]);
  for (const x of [...FIELDS, 'remarks']) assert.ok(ids.includes(x), x); // site/human.js fills in the remarks
  for (const t of onePage) {
    const u = urlOf(t), q = u.searchParams;
    assert.deepEqual([...q.keys()], ['template', 'title', ...FIELDS]);
    assert.ok(q.get('theorem').endsWith(`(${t.id})`)); assert.match(q.get('commit'), /^[0-9a-f]{40}$/);
    for (const x of t.questions) assert.ok(q.get('answers').includes(x));
    for (const l of q.get('hash').split('\n')) { const [file, sha] = l.split(' '); assert.ok(read('lean/statements.lock').includes(`${sha}  ${file}`)); }
    assert.equal(q.get('hash').split('\n').length, lean(t.id).files.length);
    assert.ok(u.href.length < 3000, `${t.id}: ${u.href.length}`); // leaves room for the reader's own text, up to 4,000
  }
});
test('step 3 says before the button that an answer is public, and offers a way without GitHub right after it', () => {
  for (const t of onePage) {
    const m = at(`${t.id}/answer/`), button = m.indexOf('id="github"'), said = m.indexOf('<strong>What you send is public, with your GitHub name.</strong> Nothing is sent until you press GitHub’s own button.');
    assert.ok(said > 0 && said < button, t.id);
    assert.match(m.slice(button), /^[^>]*>Answer on GitHub \(new tab\)<\/a>\n<details><summary>No GitHub account\?<\/summary>/);
    assert.equal(m.match(/<fieldset><legend>/g).length, t.questions.length); assert.equal(m.match(/type="radio"/g).length, 3 * t.questions.length);
    assert.ok(plain(m).includes(g.contact ? `send it to ${g.contact}` : 'GitHub is the only way to reach us for now.'));
    assert.match(plain(m), /Your answer counts for this exact text only: .*fingerprint [0-9a-f]{12}…/);
  }
});
test('the plain text has the questions, the hash and the address', () => {
  const t = g.theorems[0], s = plainText(t, { title: 'T' }, { commit: 'c', hashes: 'h' });
  for (const x of [...t.questions, '/human-needed/zeta-classical-zero-free/', 'Commit: c', 'h']) assert.ok(s.includes(x));
  assert.equal(new URL(issueUrl(t, { title: 'A & B' }, { commit: 'c', hashes: 'h' })).searchParams.get('title'), 'Statement review: A & B');
});

// ---- site/human.js on a small stand-in for the page ----------------------------------------------------
const memory = (o = {}) => ({ o, getItem: (k) => o[k] ?? null, setItem: (k, v) => { o[k] = v; }, removeItem: (k) => { delete o[k]; } });
function run({ hash = '', id, choices = {}, note = '', tab = memory(), thanks = false }) {
  choices = { ...choices };
  const on = {}, listen = (k) => (e, f) => { on[`${k} ${e}`] = f; }, moved = [];
  const el = (o) => ({ hidden: false, textContent: '', ...o });
  const parts = id ? { github: el({ href: urlOf({ id }).href }), take: el({ textContent: read(`site/human-needed/${id}/answer/index.html`).match(/<pre class="plain take"[^>]*>([\s\S]*?)<\/pre>/)[1].replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&') }),
    more: el({ value: note }), cut: el({ hidden: true }), copy: el({ textContent: 'Copy the text', addEventListener: listen('copy') }), copied: el({}), answers: el({ dataset: {}, addEventListener: listen('answers') }) }
    : thanks ? { thanks: el({}) } : { 'mertens-third': { matches: (s) => s === 'main li[id]', querySelector: () => ({ href: '/human-needed/mertens-third/' }) }, menu: { matches: () => false } };
  const js = el({ hidden: true }), nojs = el({}), copied = [];
  const world = { URL, location: { hash, replace: (x) => moved.push(x) }, addEventListener: listen('window'), navigator: { clipboard: { writeText: async (s) => copied.push(s) } },
    document: { getElementById: (x) => parts[x] ?? null, querySelectorAll: (s) => (s === '#answers :checked' ? Object.entries(choices).map(([n, value]) => ({ name: `q${n}`, value })) : s === '#answers input' ? [1, 2, 3, 4, 5, 6].flatMap((n) => ['Yes', 'No', 'Not sure'].map((value) => ({ name: `q${n}`, value, set checked(x) { if (x) choices[n] = value; else if (choices[n] === value) delete choices[n]; } }))) : s.includes('nojs') ? [nojs] : [js]),
      querySelector: (s) => { const n = s.match(/name="q(\d+)"/)[1]; return choices[n] ? { value: choices[n] } : null; } } };
  Object.defineProperty(world, 'sessionStorage', { get: () => { if (tab === 'refused') throw new Error('SecurityError'); return tab; } });
  vm.runInNewContext(read('site/human.js'), world);
  return { ...parts, choices, on, moved, js, nojs, clip: copied, q: parts.github && new URL(parts.github.href).searchParams };
}
test('an old address /review/#<id> goes on to the pages of that statement, and any other stays', () => {
  assert.deepEqual(run({ hash: '#mertens-third' }).moved, ['/human-needed/mertens-third/']);
  for (const hash of ['', '#list', '#menu', '#%']) assert.deepEqual(run({ hash }).moved, []);
  assert.equal(read('site/_redirects'), ['/review', '/review/', '/review/index.html'].map((x) => `${x} /human-needed/ 301\n`).join(''));
  for (const f of files('site').filter((x) => /\.(html|css|js)$/.test(x))) assert.doesNotMatch(read(f), /(href="|url\(|')\/review\//, f);
});
test('choices reach the link and the text, and what was not chosen stays open', () => {
  const id = old(0), t = g.theorems.find((x) => x.id === id), note = 'Costs $& and $1 & more?\nYes / no / not sure: #2';
  assert.ok(t.questions.length > 2, 'one question must stay open');
  const r = run({ id, choices: { 1: 'Yes', 2: 'Not sure' }, note }), want = t.questions.map((q, i) => `${i + 1}. ${q}\n${['Answer: Yes', 'Answer: Not sure'][i] ?? 'Yes / no / not sure: '}`).join('\n\n');
  assert.equal(r.q.get('answers'), want); assert.equal(r.q.get('remarks'), note);
  assert.ok(r.take.textContent.includes(want) && r.take.textContent.includes(`Anything else:\n${note}\n`));
  assert.deepEqual([r.js.hidden, r.nojs.hidden, r.cut.hidden], [false, true, true]);
  r.more.value = ''; r.on['answers input']();
  assert.equal(new URL(r.github.href).searchParams.has('remarks'), false); assert.doesNotMatch(r.take.textContent, /Costs/);
  assert.equal(run({ id }).q.get('answers'), urlOf(t).searchParams.get('answers'));
});
test('a long text is cut in the link only, and the page says so', async () => {
  old(0);
  for (const unit of ['word ', 'é', '𝔽', '\n']) for (const { id } of onePage) {
    const note = `a${unit.repeat(5000)}z`, r = run({ id, note });
    assert.ok(r.github.href.length <= 4000 && r.github.href.length > 3950, `${id}: ${r.github.href.length}`);
    assert.ok(note.startsWith(r.q.get('remarks').replace(/ \[…\]$/, ''))); assert.doesNotMatch(r.q.get('remarks'), /\uFFFD/);
    assert.ok(r.take.textContent.includes(note));
    assert.equal(r.cut.hidden, false); assert.match(r.cut.textContent, /too long for the link/);
    r.more.value = 'short'; r.on['answers input'](); assert.equal(r.cut.hidden, true);
  }
  const r = run({ id: old(1), note: 'n' }); await r.on['copy click']();
  assert.deepEqual(r.clip, [r.take.textContent]); assert.deepEqual([r.copied.textContent, r.copy.textContent], ['Copied', 'Copy the text']);
  r.on['answers input'](); assert.equal(r.copied.textContent, '');
  let changes = 0; Object.defineProperty(r.copied, 'textContent', { get: () => '', set: () => { changes++; } }); r.on['answers input'](); assert.equal(changes, 0, 'nothing is announced while the reader types');
  assert.doesNotMatch(read(`site/human-needed/${old(1)}/answer/index.html`), /<button[^>]*aria-live/);
});
test('answers are still there after a step back, for the same statement and text only', () => {
  const id = old(0), tab = memory(), first = run({ id, tab });
  assert.deepEqual(tab.o, {}, 'nothing is kept before the reader chooses');
  first.choices[2] = 'No'; first.more.value = 'a “note”\n2'; first.on['answers input']();
  const again = run({ id, tab });
  assert.deepEqual([again.choices, again.more.value], [{ 2: 'No' }, 'a “note”\n2']);
  assert.match(again.q.get('answers'), /Answer: No/); assert.equal(again.q.get('remarks'), 'a “note”\n2'); assert.match(again.take.textContent, /Answer: No/);
  assert.deepEqual(run({ id: old(1), tab }).choices, {});
  const other = run({ id: old(1), tab }); other.choices[1] = 'Yes'; other.on['answers input'](); assert.deepEqual(run({ id, tab }).choices, { 2: 'No' });
  const changed = memory(JSON.parse(JSON.stringify(tab.o).replace(/[0-9a-f]{64}/g, 'f'.repeat(64)))); assert.deepEqual(run({ id, tab: changed }).choices, {}, 'another fingerprint');
  run({ thanks: true, tab }); assert.deepEqual(tab.o, { 'human-needed': '{}' }, 'no answer is left'); assert.deepEqual(run({ id, tab }).choices, {});
  assert.match(read('site/human-needed/thanks/index.html'), /<script[^>]*src="\/human\.js[^>]*>[\s\S]*<h1 id="thanks">/);
});
test('the browser’s own Back button from the thanks page does not bring sent answers back', () => {
  const id = old(0), show = (r, persisted) => r.on['window pageshow']({ persisted }), state = (r) => [r.choices, r.more.value, new URL(r.github.href).searchParams.get('remarks')];
  const fill = (tab) => { const r = run({ id, tab }); r.choices[2] = 'No'; r.more.value = 'mine'; r.on['answers input'](); return r; }, full = [{ 2: 'No' }, 'mine', 'mine'], empty = [{}, '', null];
  const tab = memory(), page = fill(tab);
  show(page, true); assert.deepEqual(state(page), full, 'back from Compare');
  run({ thanks: true, tab }); show(page, true); assert.deepEqual(state(page), empty, 'the page was kept in memory'); assert.doesNotMatch(page.take.textContent, /Answer:|mine/);
  const early = run({ id, tab, choices: { 2: 'No' }, note: 'mine' }); assert.deepEqual(state(early), empty, 'the browser fills the fields before the script');
  const late = run({ id, tab }); late.choices[2] = 'No'; late.more.value = 'mine'; show(late, false); assert.deepEqual(state(late), empty, 'or after it');
  const next = fill(tab); show(next, false); assert.deepEqual(state(next), full, 'new answers are kept again');
  for (const no of ['refused', { ...memory(), setItem() { throw new Error('QuotaExceededError'); } }]) {
    const r = fill(no); run({ thanks: true, tab: no }); show(r, true); assert.deepEqual(state(r), full, 'nothing was kept, so nothing is cleared');
    assert.deepEqual(state(run({ id, tab: no, choices: { 2: 'No' }, note: 'mine' })), full);
  }
});
test('a browser that refuses to keep anything, or gives back nonsense, changes nothing else', () => {
  const id = old(0);
  for (const tab of ['refused', memory({ 'human-needed': '{' }), { ...memory(), setItem() { throw new Error('QuotaExceededError'); } }]) {
    const r = run({ id, tab, note: 'n' }); r.choices[1] = 'Yes'; r.on['answers input']();
    assert.match(r.q.get('remarks'), /n/); assert.match(new URL(r.github.href).searchParams.get('answers'), /Answer: Yes/);
  }
  run({ thanks: true, tab: 'refused' });
});
