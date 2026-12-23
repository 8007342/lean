// node --test scripts/     The page /review/ as generated (run `node scripts/build-pages.mjs` first), and its texts.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { reviewBadge, reviewCount, reviewOf, guide, lean, issueUrl, plainText, TEMPLATE, FIELDS } from './site-review.mjs';
import { read } from './site-lib.mjs';

const g = guide(), page = read('site/review/index.html');
const problems = JSON.parse(read('assets/problems.json')).problems;
const proved = problems.filter((p) => p.check?.level === 'kernel-checked');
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
test('the count on the page is the count in lean/reviews.json', () => {
  const n = reviewCount();
  assert.ok(page.includes(`<strong>${n.read} of ${n.of}</strong> read by a person`));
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
  assert.match(reviewBadge('a', fake([])), /href="\/review\/#a">Needs quick human review</);
  assert.match(reviewBadge('a', fake([a('1')])), />Statement read by a person on [^<]*2026</);
  assert.equal(reviewBadge('c', fake([])), '', 'no mark without a checked proof');
});
test('the link to a new issue fills in fields that the template has, and stays short enough', () => {
  const ids = [...read(`.github/ISSUE_TEMPLATE/${TEMPLATE}`).matchAll(/^ {4}id: (\w+)$/gm)].map((m) => m[1]);
  for (const x of FIELDS) assert.ok(ids.includes(x), x);
  const urls = [...page.matchAll(/href="(https:\/\/github\.com\/8007342\/lean\/issues\/new\?[^"]+)"/g)].map((m) => new URL(m[1].replace(/&amp;/g, '&')));
  assert.equal(urls.length, proved.length);
  for (const [i, u] of urls.entries()) {
    const q = u.searchParams, t = g.theorems[i];
    assert.deepEqual([...q.keys()], ['template', 'title', ...FIELDS]);
    assert.ok(q.get('theorem').endsWith(`(${t.id})`)); assert.match(q.get('commit'), /^[0-9a-f]{40}$/);
    for (const x of t.questions) assert.ok(q.get('answers').includes(x));
    for (const l of q.get('hash').split('\n')) { const [file, sha] = l.split(' '); assert.ok(read('lean/statements.lock').includes(`${sha}  ${file}`)); }
    assert.equal(q.get('hash').split('\n').length, lean(t.id).files.length);
    assert.ok(u.href.length < 6000, `${t.id}: ${u.href.length}`);
  }
});
test('beside every button stands that an issue is public, and the page has no form', () => {
  assert.equal(page.split('An issue is public').length - 1, proved.length);
  assert.doesNotMatch(page.slice(page.indexOf('<main')), /<(form|input|textarea)\b|mailto:/); // the menu above it has a box to filter by name
});
test('the page says that no person has reviewed, while that is so, and claims nothing new', () => {
  if (!reviewCount().read) assert.match(page, /No person has reviewed any of these statements/);
  assert.match(page, /There is no new mathematics here\./);
  assert.doesNotMatch(page, /✓|breakthrough|\b\d+ minutes?\b/i);
});
test('the plain text has the questions, the hash and the address', () => {
  const t = g.theorems[0], s = plainText(t, { title: 'T' }, { commit: 'c', hashes: 'h' });
  for (const x of [...t.questions, '/review/#zeta-classical-zero-free', 'Commit: c', 'h']) assert.ok(s.includes(x));
  assert.equal(new URL(issueUrl(t, { title: 'A & B' }, { commit: 'c', hashes: 'h' })).searchParams.get('title'), 'Statement review: A & B');
});
