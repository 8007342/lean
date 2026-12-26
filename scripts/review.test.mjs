// node --test scripts/     The pages /human-needed/ as generated (run `node scripts/build-pages.mjs` first), and their texts.
import assert from 'node:assert/strict';
import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import vm from 'node:vm';
import { reviewBadge, reviewCount, reviewOf, guide, lean, issueUrl, plainText, order, minutes, lengthOf, facts, humanPages, TEMPLATE, FIELDS } from './site-review.mjs';
import { ROOT, esc, read, set, themes, programme } from './site-lib.mjs';

const g = guide();
const problems = JSON.parse(read('assets/problems.json')).problems;
const proved = problems.filter((p) => p.check?.level === 'kernel-checked');
const files = (dir) => readdirSync(join(ROOT, dir)).flatMap((x) => (statSync(join(ROOT, dir, x)).isDirectory() ? files(`${dir}/${x}`) : [`${dir}/${x}`]));
const main = (html) => html.match(/<main[\s\S]*<\/main>/)[0];
const at = (path) => main(read(`site/human-needed/${path}index.html`));
const plain = (html) => html.replace(/<annotation[\s\S]*?<\/annotation>/g, ' ').replace(/<[^>]+>/g, ' ').replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&').replace(/\s+/g, ' ').trim();
const count = (html) => plain(html).split(' ').filter((w) => /[\p{L}\p{N}]/u.test(w)).length;
const closed = (html) => { let s = html, b; do { b = s; s = s.replace(/<details(?![^>]* open)[^>]*><summary>((?:(?!<details)[\s\S])*?)<\/summary>(?:(?!<details)[\s\S])*?<\/details>/g, '$1'); } while (s !== b); return s; }; // what is seen before anything is opened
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
test('there are three pages for each statement, one landing page and one of thanks', () => {
  const want = ['', 'thanks/', ...proved.flatMap((p) => ['', 'compare/', 'answer/'].map((s) => `${p.id}/${s}`))].map((x) => `site/human-needed/${x}index.html`);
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
    const bare = f.endsWith('/answer/index.html') ? m.replace(/<div class="(choices|more)" data-js hidden>[\s\S]*?<\/div>/g, '') : m;
    assert.doesNotMatch(bare, /<(input|textarea|select)\b/, f);
  }
});
test('the script and the pages neither send nor store a choice', () => {
  const js = read('site/human.js');
  assert.doesNotMatch(js, /fetch|XMLHttp|sendBeacon|WebSocket|Storage|cookie|indexedDB|history\.|submit|new Image|\.src\b/);
  assert.ok(Buffer.byteLength(js) < 4096); assert.ok(statSync(join(ROOT, 'site/site.js')).size < 10240);
});
test('the pages of a statement show the way: all statements, three steps, the name', () => {
  for (const t of g.theorems) for (const [i, s] of ['', 'compare/', 'answer/'].entries()) {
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
  assert.match(plain(front), /Nothing here is new mathematics\./); assert.match(plain(front), /These pages do not track you\. Your choices stay in your browser until you send them yourself\./);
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
    const m = at(`${t.id}/compare/`), open = closed(m), school = t.level === 'school', signs = m.indexOf('<details class="signs"'), row = `<dt><code>${esc(t.lines[0][0])}</code>`;
    for (const [c] of t.lines) assert.ok(open.includes(`<dt><code>${esc(c)}</code></dt>`), `${t.id}: ${c}`);
    const { defs } = lean(t.id);
    assert.equal((open.match(/aria-label="The definition of /g) ?? []).length, defs.length, t.id);
    if (t.traps.length) assert.equal(open.split('<h2>Easy to miss</h2>')[1].match(/^\n<ul>[\s\S]*?<\/ul>/)[0].split('<li>').length - 1, t.traps.length, t.id);
    assert.ok(signs > 0); assert.equal(m.startsWith('<details class="signs" open>', signs), school, t.id); assert.equal(signs < m.indexOf(row), school, t.id);
  }
});
const urlOf = (t) => new URL(at(`${t.id}/answer/`).match(/href="(https:\/\/github\.com\/8007342\/lean\/issues\/new\?[^"]+)"/)[1].replace(/&amp;/g, '&'));
test('the link to a new issue fills in fields that the template has, and stays short enough', () => {
  const ids = [...read(`.github/ISSUE_TEMPLATE/${TEMPLATE}`).matchAll(/^ {4}id: (\w+)$/gm)].map((m) => m[1]);
  for (const x of [...FIELDS, 'remarks']) assert.ok(ids.includes(x), x); // site/human.js fills in the remarks
  for (const t of g.theorems) {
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
  for (const t of g.theorems) {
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
function run({ hash = '', id, choices = {}, note = '' }) {
  const on = {}, listen = (k) => (e, f) => { on[`${k} ${e}`] = f; }, moved = [];
  const el = (o) => ({ hidden: false, textContent: '', ...o });
  const parts = id ? { github: el({ href: urlOf({ id }).href }), take: el({ textContent: read(`site/human-needed/${id}/answer/index.html`).match(/<pre class="plain take"[^>]*>([\s\S]*?)<\/pre>/)[1].replace(/&quot;/g, '"').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&amp;/g, '&') }),
    more: el({ value: note }), cut: el({ hidden: true }), copy: el({ addEventListener: listen('copy') }), answers: el({ addEventListener: listen('answers') }) }
    : { 'mertens-third': { matches: (s) => s === 'main li[id]', querySelector: () => ({ href: '/human-needed/mertens-third/' }) }, menu: { matches: () => false } };
  const js = el({ hidden: true }), nojs = el({}), copied = [];
  vm.runInNewContext(read('site/human.js'), { URL, location: { hash, replace: (x) => moved.push(x) }, addEventListener: listen('window'), navigator: { clipboard: { writeText: async (s) => copied.push(s) } },
    document: { getElementById: (x) => parts[x] ?? null, querySelectorAll: (s) => (s.includes('nojs') ? [nojs] : [js]), querySelector: (s) => { const v = choices[s.match(/name="q(\d+)"/)[1]]; return v ? { value: v } : null; } } });
  return { ...parts, on, moved, js, nojs, copied, q: parts.github && new URL(parts.github.href).searchParams };
}
test('an old address /review/#<id> goes on to the pages of that statement, and any other stays', () => {
  assert.deepEqual(run({ hash: '#mertens-third' }).moved, ['/human-needed/mertens-third/']);
  for (const hash of ['', '#list', '#menu', '#%']) assert.deepEqual(run({ hash }).moved, []);
  assert.equal(read('site/_redirects'), ['/review', '/review/', '/review/index.html'].map((x) => `${x} /human-needed/ 301\n`).join(''));
  for (const f of files('site').filter((x) => /\.(html|css|js)$/.test(x))) assert.doesNotMatch(read(f), /(href="|url\(|')\/review\//, f);
});
test('choices reach the link and the text, and what was not chosen stays open', () => {
  const id = 'example-exists-prime-ge', t = g.theorems.find((x) => x.id === id), note = 'Costs $& and $1 & more?\nYes / no / not sure: #2';
  const r = run({ id, choices: { 1: 'Yes', 2: 'Not sure' }, note }), want = `1. ${t.questions[0]}\nAnswer: Yes\n\n2. ${t.questions[1]}\nAnswer: Not sure\n\n3. ${t.questions[2]}\nYes / no / not sure: `;
  assert.equal(r.q.get('answers'), want); assert.equal(r.q.get('remarks'), note);
  assert.ok(r.take.textContent.includes(want) && r.take.textContent.includes(`Anything else:\n${note}\n`));
  assert.deepEqual([r.js.hidden, r.nojs.hidden, r.cut.hidden], [false, true, true]);
  r.more.value = ''; r.on['answers input']();
  assert.equal(new URL(r.github.href).searchParams.has('remarks'), false); assert.doesNotMatch(r.take.textContent, /Costs/);
  assert.equal(run({ id }).q.get('answers'), urlOf(t).searchParams.get('answers'));
});
test('a long text is cut in the link only, and the page says so', async () => {
  for (const unit of ['word ', 'é', '𝔽', '\n']) for (const { id } of g.theorems) {
    const note = `a${unit.repeat(5000)}z`, r = run({ id, note });
    assert.ok(r.github.href.length <= 4000 && r.github.href.length > 3950, `${id}: ${r.github.href.length}`);
    assert.ok(note.startsWith(r.q.get('remarks').replace(/ \[…\]$/, ''))); assert.doesNotMatch(r.q.get('remarks'), /\uFFFD/);
    assert.ok(r.take.textContent.includes(note));
    assert.equal(r.cut.hidden, false); assert.match(r.cut.textContent, /too long for the link/);
    r.more.value = 'short'; r.on['answers input'](); assert.equal(r.cut.hidden, true);
  }
  const r = run({ id: 'mertens-third', note: 'n' }); await r.on['copy click']();
  assert.deepEqual(r.copied, [r.take.textContent]); assert.equal(r.copy.textContent, 'Copied');
});
