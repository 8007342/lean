// node --test scripts/
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { counts, loadColour, trust } from './build-pages.mjs';

const levels = [undefined, 'kernel-checked', 'has-sorry', 'extra-axioms', 'rejected', 'unfinished', 'stale'];
const all = levels.flatMap((level) => [undefined, { date: '2026-12-20' }].map((review) => ({
  level, review,
  lines: trust({ known: 'K.', review, check: level && { level, reason: 'r', checkedAt: '2026-12-20T00:00:00Z' } }).map((x) => x.text),
})));

test('every page opens by saying the result was known', () => {
  for (const c of all) assert.equal(c.lines[0], 'Known result. It was not first proved here.');
});
test('only a kernel-checked proof is called accepted', () => {
  for (const c of all) assert.equal(c.lines.some((l) => l.includes('accepted a proof here')), c.level === 'kernel-checked');
});
test('a page with Lean here says whether a human has proof-read it', () => {
  for (const c of all.filter((x) => x.level)) assert.equal(c.lines.includes('No human has proof-read this yet.'), !c.review);
});
test('a comment in Lean code has one colour, whatever words are in it', async () => {
  const colour = await loadColour();
  const src = ['theorem a : 1 = 1 := by', '  -- the fluid at', '    -- rest with a force, from here', '  /- a block with', '     words from /- an inner -/ have -/', '  rfl -- by 1', '  exact f "from" with'];
  const lines = colour(src.join('\n')).match(/<code>([\s\S]*)<\/code>/)[1].split('\n');
  const inside = (l) => l.replace(/<span class="h3">[^<]*<\/span>/g, '').trim();
  for (const i of [1, 2, 3, 4]) assert.equal(inside(lines[i]), '', src[i]);
  assert.equal(inside(lines[5]), 'rfl'); assert.match(lines[6], /<span class="h2"> ?with<\/span>/, 'code after a comment is code again');
});
test('no page overclaims', () => {
  for (const c of all) assert.doesNotMatch(c.lines.slice(1).join(' '), /\b(first|solved|settles|breakthrough)\b/i);
});

// ---- the site as generated (run `node scripts/build-pages.mjs` first) ----
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { contrast, proofFiles, SURFACES, ROOT, set, menu as menuMade, trustSteps, trustWords } from './site-lib.mjs';
import { join } from 'node:path';

const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const problems = JSON.parse(read('assets/problems.json')).problems;
const themes = JSON.parse(read('lean/themes.json'));
const programme = JSON.parse(read('lean/programme.json'));
const modules = Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module]));
const pages = (dir = 'site') => readdirSync(join(ROOT, dir)).flatMap((f) => {
  const p = `${dir}/${f}`;
  return statSync(join(ROOT, p)).isDirectory() ? pages(p) : p.endsWith('.html') ? [p] : [];
});
const menuOf = (html) => html.match(/<details class="menu"[\s\S]*?<\/nav><\/details>/)[0];
const landmarksData = JSON.parse(read('lean/landmarks.json'));
const allIds = [...problems.map((p) => `/p/${p.id}/`), ...programme.problems.map((m) => `/millennium/${m.id}/`), ...landmarksData.problems.map((m) => `/known/${m.id}/`)];

const listed = (id) => read('site/problems/index.html').match(new RegExp(`<section class="names" id="${id}">[\\s\\S]*?<ul>(.*)</ul></section>`))[1];
const names = () => themes.groups.map((g) => listed(g.id)).join('');
const groupOf = (href) => themes.groups.find((g) => g.order.includes(href.split('/')[2]) && allIds.includes(href));
test('on every page the menu names all theorems of the group of that page, and leads to the lists of all others', () => {
  for (const f of pages()) {
    const menu = menuOf(read(f)), own = groupOf(f.slice(4).replace('index.html', ''));
    for (const href of allIds) assert.equal(menu.split(`href="${href}"`).length - 1, own && groupOf(href) === own ? 1 : 0, `${f}: ${href}`);
    for (const g of themes.groups) assert.ok(menu.includes(g === own ? `<details class="grp" open><summary>${g.title} <span class="gn">` : `<a class="grp" href="/problems/#${g.id}">${g.title} <span class="gn">`), `${f}: ${g.title}`);
    assert.match(menu, /href="\/"/); assert.match(menu, /href="\/centilean\/"/); assert.match(menu, /href="\/board\/"/);
  }
});
test('the page of all problems names each of them once, in its group, as the menu does: the menu takes its lists from there', () => {
  for (const g of themes.groups) assert.deepEqual([...listed(g.id).matchAll(/<li><a href="([^"]+)"/g)].map((m) => m[1].split('/')[2]), g.order, g.id);
  const plain = (s) => s.replace(' aria-current="page"', '');
  for (const href of allIds) { const ul = menuOf(read(`site${href}index.html`)).match(/<details class="grp" open>[\s\S]*?<ul>(.*?)<\/ul>/)[1]; assert.equal(plain(ul), listed(groupOf(href).id), href); }
  const js = read('site/site.js'); assert.match(js, /fetch\('\/problems\/'\)/); assert.match(js, /a\.hash\.slice\(1\)/);
});
test('a page does not grow with the number of theorems in other groups', () => {
  const at = (extra, group, current) => {
    const more = Array.from({ length: extra }, (_, i) => ({ ...problems[0], id: `more-${i}`, title: `One more theorem ${i}` }));
    const t = { ...themes, problems: { ...themes.problems, ...Object.fromEntries(more.map((p) => [p.id, { ...themes.problems[problems[0].id], group }])) } };
    set({ problems: [...problems, ...more], themes: t, programme, landmarks: landmarksData, pages: ['/human-needed/'], human: { read: 0, of: 50 }, counts: counts([...problems, ...more], modules, programme, landmarksData) });
    return menuMade(current).replace(/\d+/g, '0').length; // only the counts may change
  };
  for (const current of ['/', '/human-needed/ns-scaling/answer/', '/progress/']) for (const g of themes.groups.filter((x) => x.id !== 'millennium')) assert.equal(at(100, g.id, current), at(0, g.id, current), `${current}, ${g.id}`);
  assert.equal(at(100, 'navier-stokes', '/p/mertens-first/'), at(0, 'navier-stokes', '/p/mertens-first/')); assert.ok(at(100, 'primes', '/p/mertens-first/') > at(0, 'primes', '/p/mertens-first/'));
  for (const f of pages('site/human-needed')) assert.ok(Buffer.byteLength(menuOf(read(f))) < 7 * 1024, f);
});
test('every group lists its problems once, in an order chosen by hand', () => {
  assert.deepEqual(themes.groups.flatMap((g) => g.order).sort(), allIds.map((h) => h.split('/')[2]).sort());
  for (const g of themes.groups) for (const id of g.order) assert.equal(themes.problems[id].group, g.id, id);
  const menu = menuOf(read('site/p/mertens-first/index.html'));
  const at = ['mertens-first', 'mertens-second', 'mertens-third'].map((id) => menu.indexOf(`/p/${id}/`));
  assert.ok(at.every((x) => x > 0)); assert.deepEqual(at, [...at].sort((x, y) => x - y));
});
test('the menu says in words how far to trust each theorem, and its marks say the same', () => {
  const items = [...names().matchAll(/<a href="\/(p|millennium|known)\/([^"/]+)\/">.*?<\/a>/g)];
  assert.equal(items.length, allIds.length);
  for (const [i, kind, id] of items) {
    const said = i.match(/([^<>]+)<\/span><\/a>$/)[1];
    if (kind === 'millennium') { assert.equal(said, 'Not proved here'); assert.doesNotMatch(i, /class="mk"/); continue; }
    if (kind === 'known') { assert.equal(said, 'Proved in Lean elsewhere, not here'); assert.doesNotMatch(i, /class="mk"/); continue; }
    const p = problems.find((x) => x.id === id), checked = p.check?.level === 'kernel-checked';
    assert.equal(said.startsWith('Checked by Lean'), checked, id);
    assert.equal(/not by a person/.test(said), checked && !p.review, id);
    const on = [...i.match(/class="mk" aria-hidden="true">(.*?)<\/span>/)[1].matchAll(/<i( class="on")?><\/i>/g)].map((m) => Boolean(m[1]));
    assert.deepEqual(on, trustSteps({ ...p, module: modules[id] }), id);
  }
});
test('the steps to trust are counted from the checks, and no step is skipped over', () => {
  const at = (level, review) => trustSteps({ module: 'M', check: level && { level }, review });
  assert.deepEqual(at('kernel-checked'), [true, true, true, false]);
  assert.deepEqual(at('kernel-checked', { date: 'd' }), [true, true, true, true]);
  assert.deepEqual(at('unfinished'), [true, true, false, false]);
  for (const l of [undefined, 'has-sorry', 'extra-axioms', 'rejected', 'stale']) assert.deepEqual(at(l), [true, false, false, false], l);
  assert.deepEqual(trustSteps({}), [false, false, false, false]);
  for (const l of levels) assert.equal(trustWords({ module: 'M', check: l && { level: l } }).startsWith('Checked by Lean'), l === 'kernel-checked');
  const menu = menuOf(read('site/index.html')), n = (f) => problems.filter(f).length;
  assert.ok(menu.includes(`<span>Replayed by the Lean kernel</span> <b>${n((p) => p.check?.level === 'kernel-checked')} of ${n((p) => modules[p.id])}</b>`));
  assert.ok(menu.includes(`<span>Statement read by a person</span> <b>${n((p) => p.review)} of ${n((p) => modules[p.id])}</b>`));
  assert.match(menu, /Millennium problems <span class="gn">none proved here</);
});
test('Human Needed, Findings and the map are in the menu only when the build makes them, right after Home', () => {
  const make = (pages, human = { read: 0, of: 25 }) => { set({ problems, themes, programme, pages, human, counts: counts(problems, modules, programme) }); return [...menuMade('/').matchAll(/<a (?:class="grp" )?href="([^"]+)"/g)].map((m) => m[1]); };
  assert.equal(make(undefined)[1].startsWith('/problems/#'), true);
  assert.deepEqual(make(['/graph/', '/findings/', '/human-needed/']).slice(0, 4), ['/', '/human-needed/', '/findings/', '/graph/']);
  make(['/human-needed/']);
  assert.ok(menuMade('/').includes('<a href="/human-needed/">Human Needed <span class="gn">25 waiting for a reader</span>'));
  assert.ok(menuMade('/human-needed/').includes('<a href="/human-needed/" aria-current="page">'));
  assert.ok(menuMade('/human-needed/mertens-third/compare/').includes('<a href="/human-needed/" aria-current="true">'));
  make(['/human-needed/'], { read: 25, of: 25 });
  assert.ok(menuMade('/').includes('Human Needed <span class="gn">all 25 read</span>'));
  assert.deepEqual(make(['/findings/']).slice(-2), ['/progress/', '/board/']); // CentiLEAN lives in the group "How we measure progress"
});
test('the menu needs no script: it is made of a details element and links', () => {
  const menu = menuOf(read('site/index.html'));
  assert.match(menu, /^<details class="menu"/);
  assert.equal((menu.match(/<a class="grp" href="\/problems\/#/g) ?? []).length, themes.groups.length);
  assert.match(menu, /<li class="find" hidden>/); // the filter needs a script, which shows it
});
test('every problem has a group, a motif and colours with contrast of at least 4.5', () => {
  const ids = new Set(themes.groups.map((g) => g.id));
  for (const id of allIds.map((h) => h.split('/')[2])) {
    const t = themes.problems[id];
    assert.ok(t, `${id} has no theme`);
    assert.ok(ids.has(t.group), `${id}: unknown group`);
    assert.ok(existsSync(join(ROOT, `lean/motifs/${t.motif}.svg`)), `${id}: no motif ${t.motif}`);
    assert.ok(t.card && t.caption);
    for (const s of SURFACES.light) assert.ok(contrast(t.accent, s) >= 4.5, `${id} light on ${s}: ${contrast(t.accent, s).toFixed(2)}`);
    for (const s of SURFACES.dark) assert.ok(contrast(t.accentDark, s) >= 4.5, `${id} dark on ${s}: ${contrast(t.accentDark, s).toFixed(2)}`);
  }
});
test('a problem with a module and no check is shown as in progress', () => {
  const lines = trust({ known: 'K.', module: 'M' }).map((x) => x.text);
  assert.equal(lines[0], 'Known result. It was not first proved here.');
  assert.ok(lines.includes('In progress. Not proved here.'));
  assert.ok(lines.includes('No human has proof-read this yet.'));
  assert.ok(!lines.some((l) => l.includes('accepted a proof here')));
  for (const p of problems.filter((x) => modules[x.id] && !x.check)) {
    const html = read(`site/p/${p.id}/index.html`);
    assert.match(html, /In progress/);
    assert.doesNotMatch(html, /accepted a proof here|Checked by the Lean kernel/);
  }
});
test('the Millennium pages say we proved none, give a date and sources, and have no check marks', () => {
  assert.equal(programme.problems.length, 7);
  assert.equal(programme.asOf, '2026-12-20');
  for (const m of programme.problems) {
    const html = read(`site/millennium/${m.id}/index.html`);
    assert.match(html, /We have proved none of the Millennium problems\./);
    assert.ok(html.includes(`as our research notes recorded it on ${Number((m.asOf ?? programme.asOf).slice(8))} December 2026`), m.id);
    // The description that a search engine shows has the same date as the page.
    assert.ok(html.match(/<meta name="description" content="([^"]*)"/)[1].includes(`as of ${Number((m.asOf ?? programme.asOf).slice(8))} December 2026`), m.id);
    assert.doesNotMatch(html, /✓|accepted a proof here|Checked by the Lean kernel/);
    assert.ok(m.sources.length >= 2 && m.plan.length >= 1 && m.accepted && m.claimed.length);
    assert.doesNotMatch(html.replace(/We have proved none of the Millennium problems\./g, ''), /\bwe (have )?(solved|proved)\b/i);
  }
});
test('the landing page separates what works today from what is planned, and does not overclaim', () => {
  const html = read('site/index.html');
  assert.match(html, /What works today/); assert.match(html, /Not yet/);
  assert.match(html, /have not yet contributed to a proof/);
  assert.match(html, /We have proved none of the Millennium problems\./);
  assert.doesNotMatch(html.replace(/<[^>]+>/g, ' '), /\b(solved a\b|breakthrough|faster than|chance of success is \d|\d\s?%)/i);
  for (const p of problems) assert.match(html, new RegExp(`href="/p/${p.id}/"`));
});
test('CentiLEAN is called a proposal under review, and shows no chance', () => {
  const html = read('site/centilean/index.html');
  assert.match(html, /proposal under review/);
  assert.match(html, /No chance|no chance/);
  assert.doesNotMatch(html, /✓|\d\s?%/);
  assert.match(html, /git switch -c my-attempt/);
});
test('every problem says what exists elsewhere, with references', () => {
  for (const p of problems) {
    const html = read(`site/p/${p.id}/index.html`);
    assert.match(html, /<h2>Made here, and what exists elsewhere<\/h2>/);
    assert.ok(p.elsewhere.links.length >= 1, p.id);
    for (const l of p.elsewhere.links) if (l.url) assert.match(l.url, /^https:\/\//);
  }
});
test('old addresses still exist', () => {
  assert.ok(existsSync(join(ROOT, 'site/problems/index.html')));
  for (const p of problems) assert.ok(existsSync(join(ROOT, `site/p/${p.id}/index.html`)));
  assert.ok(readdirSync(join(ROOT, 'site/blob')).length > 0);
  assert.match(read('site/problems/index.html'), /works without JavaScript/);
});
test('at most 10 KB of script, and no request to another site', () => {
  assert.ok(statSync(join(ROOT, 'site/site.js')).size <= 10240);
  for (const f of pages()) {
    const html = read(f);
    assert.doesNotMatch(html, /<script[^>]+src="https?:/); assert.doesNotMatch(html, /<link[^>]+href="https?:/); assert.doesNotMatch(html, /<img[^>]+src="https?:/);
    const more = f === 'site/graph/index.html' ? ['/graph.js'] : f === 'site/human-needed/index.html' || /^site\/human-needed\/(.*\/(answer(\/\d+)?|send)|thanks)\/index\.html$/.test(f) ? ['/human.js'] : html.includes('<figure class="film"') ? ['/film.js'] : [];
    assert.equal((html.match(/<script/g) ?? []).length, 1 + more.length, `${f}: one script only, /graph.js on the graph page, /film.js beside a film, /human.js where people choose or answer, and where the answers are cleared`);
    for (const s of more) assert.ok(html.includes(`<script defer src="${s}"></script>`), f);
  }
  assert.doesNotMatch(read('site/site.css'), /url\(["']?https?:|@import/);
});
test('check marks appear only on checked Lean code', () => {
  for (const f of pages()) {
    const html = read(f);
    const marks = (html.match(/✓/g) ?? []).length;
    assert.equal(marks, (html.match(/✓ Checked by the Lean kernel/g) ?? []).length, f);
  }
});
test('every picture of the characters has a description and a caption, and no writing inside', async () => {
  const { scene, sceneNames } = await import('./characters.mjs');
  for (const n of sceneNames) {
    const s = scene(n);
    assert.match(s, /aria-label="[^"]{30,}"/); assert.match(s, /<figcaption>[^<]{20,}/); assert.doesNotMatch(s, /<text/);
    assert.ok((s.match(/class="tail"/g) ?? []).length <= 1, `${n}: Tlatoāni has exactly one tail`);
  }
});

// ---- proof pages (plan/proofreading-ux.md) ----
import { declarations, distinct, isLong, meant, named } from './proof-page.mjs';
const text = (html) => html.replace(/<[^>]+>/g, '').replace(/&(lt|gt|quot|amp|#x3C|#x26|#39);/g, (m, k) => ({ lt: '<', gt: '>', quot: '"', amp: '&', '#x3C': '<', '#x26': '&', '#39': "'" })[k]);
const count = (s, x) => s.split(x).length - 1;
const proofPages = problems.filter((p) => modules[p.id]).map((p) => {
  const m = modules[p.id];
  const stmt = read(`lean/LeanBoard/Statements/${m}.lean`);
  const files = [...[...stmt.matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((x) => `lean/LeanBoard/Defs/${x[1]}.lean`), ...proofFiles(m)];
  const parsed = distinct(files.map((f) => ({ id: f.split('/').pop().replace('.lean', ''), src: read(f), decls: declarations(read(f)) })));
  const md = existsSync(join(ROOT, `lean/explain/${p.id}.md`)) ? read(`lean/explain/${p.id}.md`) : '';
  return { id: p.id, html: read(`site/p/${p.id}/index.html`), files, long: isLong(proofFiles(m).map(read)), decls: parsed.flatMap((f) => f.decls.map((d) => ({ ...d, src: f.src }))), md, stmt, stmtPath: `lean/LeanBoard/Statements/${m}.lean` };
});
const section = (html, id) => html.match(new RegExp(`<section id="${id}">[\\s\\S]*?(?=<section id=|</main>)`))?.[0] ?? '';

test('the parser finds every declaration, and no name twice', () => {
  const n = Object.fromEntries(proofPages.map((x) => [x.id, x.decls.length]));
  for (const x of proofPages) {
    const words = x.files.map((f) => (read(f).replace(/^\/-![\s\S]*?-\//gm, '').match(/^(?:@\[[^\]]*\] )?(?:(?:private|local|noncomputable|scoped(?:\[\w+\])?) )*(?:theorem|lemma|def|abbrev|inductive|structure|instance|notation) /gm) ?? []).length).reduce((a, b) => a + b);
    assert.equal(n[x.id], words, x.id);
    assert.equal(new Set(x.decls.map((d) => d.name)).size, x.decls.length, x.id);
  }
});
test('a structure keeps its docstring and the comments of its fields', () => {
  const [d, e] = declarations('/-- Doc. -/\nstructure S (n : Nat) : Prop where\n  /-- Field. -/\n  a : n = n\n\n/-- Two. -/\nnoncomputable\ndef f : Nat := 1\n');
  assert.deepEqual([d.name, d.start, d.end, d.doc], ['S', 0, 4, 'Doc.']);
  assert.deepEqual([e.name, e.start, e.doc], ['f', 5, 'Two.']);
});
test('a proof on the line of its statement is read, and a comment about the file is not', () => {
  const src = '/-!\n# File\n\ntheorem of Borel says so.\n-/\nlemma a (x : Nat) : x = x := by simp\n\nlemma b : 1 = 1 := by\n  rfl\n';
  assert.deepEqual(declarations(src).map((d) => [d.name, d.at, d.split, d.end]), [['a', 5, 6, 6], ['b', 7, 8, 9]]);
});
test('an instance without a name gets a number, with or without arguments', () => {
  const src = 'instance : Inhabited Nat := ⟨0⟩\n\ninstance (n : Nat) : Decidable (n = 0) := by\n  infer_instance\n\ninstance named (n : Nat) : Decidable (n = 1) := by\n  infer_instance\n';
  assert.deepEqual(declarations(src).map((d) => d.name), ['instance-1', 'instance-2', 'named']);
});
test('two files define the same name: the code means its own one, or the one that it writes in full', () => {
  const F = [['defs', 'Defs', 'namespace Tiles\ndef board : Nat := 1\ndef Good : Prop := board = 1\n'], ['lemma', 'Tools', 'namespace My.Tools\ndef board : Nat := 2\nlemma a : board = 2 := by\n  rfl\n'], ['main', 'Main', 'lemma b : board = 2 := by\n  rfl\n']].map(([role, id, src]) => ({ role, id, src, decls: declarations(src) }));
  distinct(F); const all = new Map(F.flatMap((f) => f.decls.map((d) => [d.name, { ...d, file: f }]))), names = (f, code, self) => meant(named(code, all, self, false), f, code, all, self).map((d) => d.name);
  assert.deepEqual([names(F[0], 'def Good : Prop := board = 1', 'Good'), names(F[1], 'lemma a : board = 2', 'a'), names(F[2], 'lemma b : board = 2', 'b'), names(F[2], 'lemma c : Tiles.board = 1', 'c')], [['board'], ['Tools.board'], ['Tools.board'], ['board']]);
});
test('every declaration has one home, with its whole code', () => {
  for (const x of proofPages) for (const d of x.decls) {
    assert.equal(count(x.html, ` id="decl-${d.name}"`), 1, `${x.id}: ${d.name}`);
    const home = text(x.html.slice(x.html.indexOf(` id="decl-${d.name}"`)));
    const L = d.src.split('\n');
    // In a very long proof a lemma may have its statement here and its proof in the file only (compared below).
    const away = x.long && !x.html.includes(` id="code-${d.name}"`) && d.split < d.end;
    if (away) assert.match(home.slice(0, 4000 + 200 * (d.end - d.start)), new RegExp(`Lean proof, ${d.end - d.split} lines?, from line ${d.split + 1} of`), `${x.id}: ${d.name}`);
    const parts = away ? [[d.start, d.split]] : d.split === undefined ? [[d.start, Math.min(d.end, d.start + 1)], [d.end - 1, d.end]] : [[d.start, d.split], [d.split, d.end]];
    for (const [a, b] of parts) assert.ok(home.includes(L.slice(a, b).join('\n')), `${x.id}: ${d.name}, lines ${a + 1} to ${b}`);
  }
});
test('the Lean named in a step is in the text, open, with its proof closed', () => {
  for (const x of proofPages.filter((y) => y.md)) {
    const proof = section(x.html, 'statement') + section(x.html, 'proof'); // definitions stand with the statement
    for (const [, names] of x.md.matchAll(/^lean: (.+)$/gm)) for (const n of names.split(', ')) assert.match(proof, new RegExp(` id="decl-${n.replace(/\./g, '\\.')}"`), `${x.id}: ${n}`);
    assert.doesNotMatch(proof, /<details class="decl">/);
    assert.doesNotMatch(x.html, /<details class="pf" open/);
    assert.doesNotMatch(section(x.html, 'process') + proof, /In Lean: <a href="#lean-/);
  }
});
test('old addresses of Lean files still lead somewhere, and ids are unique', () => {
  for (const x of proofPages) {
    for (const f of x.files) assert.ok(x.html.includes(` id="${f.includes('/Defs/') ? 'defs' : 'lean'}-${f.split('/').pop().replace('.lean', '')}"`), f);
    assert.ok(x.html.includes(` id="statement-${modules[x.id]}"`));
    for (const f of [...x.files, x.stmtPath]) {
      const pre = f.includes('/Defs/') ? 'file-defs' : f.includes('/Statements/') ? 'file-statement' : 'lean';
      const [, blob] = x.html.match(new RegExp(`id="${pre}-${f.split('/').pop().replace('.lean', '')}"><p class="small"><a href="(/blob/\\w+\\.txt)"`)) ?? [];
      assert.equal(read(`site${blob}`), read(f), f);
    }
  }
  for (const f of pages()) { const ids = [...read(f).matchAll(/ id="([^"]+)"/g)].map((m) => m[1]); assert.equal(new Set(ids).size, ids.length, f); }
});
test('every marked phrase opens a preview, and every preview is reached', () => {
  for (const x of proofPages) {
    assert.doesNotMatch(x.html, /\]\((ref|lean):/);
    const refs = section(x.html, 'refs');
    const popovers = [...refs.matchAll(/<div popover class="pv" id="([^"]+)"/g)].map((m) => m[1]);
    const targets = [...x.html.matchAll(/class="ref[^"]*" popovertarget="([^"]+)"/g)].map((m) => m[1]);
    assert.deepEqual(new Set(targets), new Set(popovers), x.id);
    assert.doesNotMatch(refs, /class="shiki|<details/);
    for (const [, url] of refs.matchAll(/target="_blank"[^>]*|href="(http:[^"]*)"/g)) assert.equal(url, undefined);
  }
});
test('formulas keep their source, and no block sits inside a paragraph', () => {
  for (const x of proofPages.filter((y) => y.md)) {
    assert.equal(count(section(x.html, 'proof'), 'class="tex"'), (x.md.match(/\$\$[\s\S]+?\$\$/g) ?? []).length, x.id);
    for (const [p] of x.html.matchAll(/<p[ >](?:(?!<\/p>)[\s\S])*/g)) assert.doesNotMatch(p.slice(2), /<(details|div|pre|p)[ >]/, `${x.id}: ${p.slice(0, 80)}`);
  }
});
test('names used by a declaration are found, and variables are not', () => {
  const of = (id, name, inProof) => {
    const x = proofPages.find((y) => y.id === id), d = x.decls.find((y) => y.name === name), L = d.src.split('\n');
    return named((inProof ? L.slice(d.split, d.end) : L.slice(d.at, d.split)).join('\n'), new Map(x.decls.map((y) => [y.name, y])), name, inProof).map((y) => y.name);
  };
  for (const n of ['IsDesign', 'decode', 'Cert', 'refute']) assert.ok(of('erdos-835', 'refute_sound').includes(n), n);
  assert.ok(of('erdos-269-infinite', 'tail_bound', true).includes('sum_inv_sq_le'));
  assert.deepEqual(of('erdos-1084-easy-upper-d2', 'easy_upper_d2'), ['f']);
  assert.deepEqual(of('erdos-1084-easy-upper-d2', 'sector_inner'), []);
  assert.ok(of('erdos-269-infinite', 'tail_lcm_two').includes('a'));
  assert.ok(!of('erdos-269-infinite', 'tail_bound').includes('a'));
});
test('the check mark stands on proofs only, never on a statement, a step or a preview', () => {
  for (const x of proofPages) {
    for (const [, s] of x.html.matchAll(/<details class="decl"[^>]*><summary>(.*?)<\/summary>/g)) assert.doesNotMatch(s, /✓/);
    for (const [, s] of x.html.matchAll(/<h3[^>]*>(.*?)<\/h3>/g)) assert.doesNotMatch(s, /✓/);
    assert.doesNotMatch(section(x.html, 'refs'), /✓/);
    assert.match(x.md ? x.html : 'compare the two', /compare the two/);
    assert.ok(x.html.length < 400000, x.id);
  }
});

test('every drawing in lean/figures is one figure with a spoken label and a caption, made by a script in tools/figures', () => {
  const dir = join(ROOT, 'lean/figures');
  for (const f of readdirSync(dir).filter((x) => x.endsWith('.html'))) {
    const s = readFileSync(join(dir, f), 'utf8').trim();
    assert.match(s, /^<figure[ >][\s\S]*<\/figure>$/, f);
    assert.match(s, /<svg [^>]*role="img"[^>]*aria-label="[^"]{20,}"/, f);
    assert.match(s, /<figcaption>[^<]{10,}/, f);
    assert.ok(!/<script|on[a-z]+=|href=/i.test(s), `${f}: no scripts or links in a drawing`);
    assert.ok(existsSync(join(ROOT, 'tools/figures', f.replace(/\.html$/, '.lua'))), `${f}: tools/figures/${f.replace(/\.html$/, '.lua')}`);
  }
});

test('a theorem proved elsewhere says that it is not proved here, has no check marks, and links to our cases of it', () => {
  for (const m of landmarksData.problems) {
    const html = read(`site/known/${m.id}/index.html`);
    assert.match(html, /This theorem is not proved here\./);
    assert.match(html, /Proved in Lean elsewhere, not here/);
    assert.doesNotMatch(html, /✓|accepted a proof here|Checked by the Lean kernel/);
    assert.ok(existsSync(join(ROOT, m.research)), m.research);
    assert.ok(m.sources.length >= 3 && m.history.length && m.lean.length && m.plan.length);
    for (const id of m.ours) assert.ok(problems.some((p) => p.id === id) && html.includes(`/p/${id}/`), id);
    assert.doesNotMatch(html.replace(/This theorem is not proved here\./g, ''), /\bwe (have )?(solved|proved) (it|the theorem|Fermat)/i);
  }
});

test('bold and italic marks become HTML, and no reader sees their stars', async () => {
  const { emphasis } = await import('./proof-page.mjs');
  assert.equal(emphasis('**So \uE0000\uE001 grows.** An *old* remark'), '<strong>So \uE0000\uE001 grows.</strong> An <em>old</em> remark');
  assert.equal(emphasis('2 * G * t and a*b*c'), '2 * G * t and a*b*c');
  for (const p of problems) {
    const text = read(`site/p/${p.id}/index.html`).replace(/<pre[\s\S]*?<\/pre>/g, '').replace(/<code[\s\S]*?<\/code>/g, '');
    assert.doesNotMatch(text, /\*\*/, p.id);
  }
});

test('lines that start with a dash in an explanation are a real list on the page', () => {
  let lists = 0;
  for (const p of problems) {
    const f = join(ROOT, `lean/explain/${p.id}.md`);
    if (!existsSync(f)) continue;
    const items = (readFileSync(f, 'utf8').match(/^- /gm) ?? []).length;
    if (!items) continue;
    lists++;
    const html = read(`site/p/${p.id}/index.html`);
    assert.doesNotMatch(html, /<p[^>]*>- /, p.id);
    assert.ok((html.match(/<li>/g) ?? []).length >= items, p.id);
  }
  assert.ok(lists > 0);
});

test('a page with a painting names its licence once, and no other page does', async () => {
  const { readdirSync, readFileSync } = await import('node:fs');
  const site = new URL('../site/', import.meta.url);
  const pages = readdirSync(site, { recursive: true }).filter((f) => f.endsWith('.html')).map((f) => [f, readFileSync(new URL(f, site), 'utf8')]);
  const painted = pages.filter(([, h]) => h.includes('src="/art/'));
  assert.ok(painted.length > 10);
  for (const [f, h] of pages) assert.equal(h.split('rel="license"').length - 1, h.includes('src="/art/') ? 1 : 0, f);
});

test('every chosen picture is in the gallery and at its place, and no film starts by itself or loads before it is asked for', () => {
  const list = JSON.parse(read('lean/art/choices.json')), site = JSON.parse(read('lean/art/pictures.json')), html = read('site/pictures/index.html');
  assert.equal(new Set(list.map((c) => c.n)).size, list.length);
  assert.ok(!Object.values(site).some((p) => p.trial), 'nothing is on trial');
  for (const c of list) {
    assert.ok(c.alt.length > 40 && c.candidates.includes(c.recommended), c.theme);
    if (c.closed) { // not taken: shown nowhere
      assert.ok(!c.chosen && !html.includes(`id="n${c.n}"`) && !Object.values(site).some((p) => p.n === c.n) && !existsSync(join(ROOT, `site/art/choose/${c.n}-1.webp`)), c.theme);
      continue;
    }
    if (!c.chosen) { // only in the part "Waiting for a choice", with every candidate
      assert.ok(html.indexOf(`id="n${c.n}"`) > html.indexOf('id="waiting"') && !Object.values(site).some((p) => p.n === c.n), c.theme);
      for (const n of c.candidates) { assert.ok(html.includes(`src="/art/choose/${c.n}-${n}.webp"`)); assert.ok(existsSync(join(ROOT, `site/art/choose/${c.n}-${n}.webp`))); }
      continue;
    }
    assert.ok(c.candidates.includes(c.chosen) && c.chosenBy, c.theme);
    const [key, p] = Object.entries(site).find(([, x]) => x.n === c.n), scene = c.place.startsWith('scene');
    assert.equal(p.candidate, `${c.place}:${c.chosen}`);
    for (const end of ['', scene ? '-600' : '-800']) assert.ok(existsSync(join(ROOT, `site/art/${key}${end}.webp`)), key);
    assert.ok(html.includes(`src="/art/${key}-${scene ? 600 : 800}.webp"`), key);
    if (!scene && ['centilean', 'graph'].includes(c.theme)) assert.ok(read(`site/${c.theme}/index.html`).split('<h1')[0].includes(`src="/art/${c.theme}-800.webp"`), key);
    else if (c.theme === 'centilean') assert.ok(read('site/centilean/index.html').split('id="next"')[1].includes(`src="/art/${key}-600.webp"`) && c.caption, key);
    else if (scene) {
      const at = read(`site/p/${c.theme}/index.html`).split(`id="proof-${c.step}"`)[1].split('class="pstep"')[0];
      assert.ok(at.includes(`src="/art/${key}-600.webp"`), `${key} is not at step ${c.step}`);
      assert.ok(at.indexOf('/art/') < at.indexOf('class="inlean"') && c.caption, key);
    } else if (c.theme === 'millennium' && c.place !== 'hero') assert.ok(read(`site/millennium/${c.place}/index.html`).includes(`src="/art/${key}-800.webp"`), key);
  }
  for (const f of pages()) for (const [v] of read(f).matchAll(/<video[\s\S]*?<\/video>/g)) {
    assert.match(v, /preload="none"/); assert.doesNotMatch(v, /autoplay/);
    for (const [, src] of v.matchAll(/(?:src|poster)="([^"]+)"/g)) assert.ok(existsSync(join(ROOT, 'site', src)), src);
  }
});
