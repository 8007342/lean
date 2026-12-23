// node --test scripts/
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { trust } from './build-pages.mjs';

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
test('no page overclaims', () => {
  for (const c of all) assert.doesNotMatch(c.lines.slice(1).join(' '), /\b(first|solved|settles|breakthrough)\b/i);
});

// ---- the site as generated (run `node scripts/build-pages.mjs` first) ----
import { existsSync, readFileSync, readdirSync, statSync } from 'node:fs';
import { contrast, SURFACES, ROOT } from './site-lib.mjs';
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
const allIds = [...problems.map((p) => `/p/${p.id}/`), ...programme.problems.map((m) => `/millennium/${m.id}/`)];

test('the menu lists every problem exactly once, in a group, on every page', () => {
  for (const f of pages()) {
    const menu = menuOf(read(f));
    for (const href of allIds) assert.equal(menu.split(`href="${href}"`).length - 1, 1, `${f}: ${href}`);
    for (const g of ['Erdős problems', 'Millennium problems', 'Classics and warm-ups']) assert.match(menu, new RegExp(`<summary>${g}</summary>`));
    assert.match(menu, /href="\/"/); assert.match(menu, /href="\/centilean\/"/); assert.match(menu, /href="\/board\/"/);
  }
});
test('the menu says how far each problem is, in words beside the bar, and shows no bar without a plan', () => {
  const menu = menuOf(read('site/index.html'));
  const items = [...menu.matchAll(/<a href="\/(?:p|millennium)\/[^"]+">.*?<\/a>/g)].map((m) => m[0]);
  assert.equal(items.length, allIds.length);
  for (const i of items) {
    assert.match(i, /<span class="mt">[^<]+<\/span>/);
    const [, done, of] = i.match(/(\d+) of (\d+) lemmas/) ?? [];
    if (of) assert.ok(i.includes(`flex:${done}"`) && i.includes(`flex:${of - done}"`), i);
    if (/No plan/.test(i)) assert.match(i, /<span class="mb" aria-hidden="true"><\/span>/);
    if (i.includes('/millennium/')) assert.match(i, /No plan here yet/);
  }
});
test('the menu needs no script: it is made of details elements', () => {
  const menu = menuOf(read('site/index.html'));
  assert.match(menu, /^<details class="menu"/);
  assert.equal((menu.match(/<details class="grp"/g) ?? []).length, 3);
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
    assert.match(html, /20 December 2026/);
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
    assert.equal((html.match(/<script/g) ?? []).length, 1, `${f}: one script only`);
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
import { declarations, named } from './proof-page.mjs';
const text = (html) => html.replace(/<[^>]+>/g, '').replace(/&(lt|gt|quot|amp|#x3C|#x26|#39);/g, (m, k) => ({ lt: '<', gt: '>', quot: '"', amp: '&', '#x3C': '<', '#x26': '&', '#39': "'" })[k]);
const count = (s, x) => s.split(x).length - 1;
const proofPages = problems.filter((p) => modules[p.id]).map((p) => {
  const m = modules[p.id];
  const dir = `lean/LeanBoard/Proofs/${m}`;
  const stmt = read(`lean/LeanBoard/Statements/${m}.lean`);
  const files = [...[...stmt.matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((x) => `lean/LeanBoard/Defs/${x[1]}.lean`), `${dir}.lean`,
    ...(existsSync(join(ROOT, dir)) ? readdirSync(join(ROOT, dir)).map((f) => `${dir}/${f}`) : [])];
  const md = existsSync(join(ROOT, `lean/explain/${p.id}.md`)) ? read(`lean/explain/${p.id}.md`) : '';
  return { id: p.id, html: read(`site/p/${p.id}/index.html`), files, decls: files.flatMap((f) => declarations(read(f)).map((d) => ({ ...d, src: read(f) }))), md, stmt, stmtPath: `lean/LeanBoard/Statements/${m}.lean` };
});
const section = (html, id) => html.match(new RegExp(`<section id="${id}">[\\s\\S]*?(?=<section id=|</main>)`))?.[0] ?? '';

test('the parser finds every declaration, and no name twice', () => {
  const n = Object.fromEntries(proofPages.map((x) => [x.id, x.decls.length]));
  for (const x of proofPages) {
    const words = x.files.map((f) => (read(f).replace(/^\/-![\s\S]*?-\//gm, '').match(/^(?:@\[[^\]]*\] )?(?:(?:private|noncomputable|scoped(?:\[\w+\])?) )*(?:theorem|lemma|def|abbrev|inductive|structure|instance|notation) /gm) ?? []).length).reduce((a, b) => a + b);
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
test('every declaration has one home, with its whole code', () => {
  for (const x of proofPages) for (const d of x.decls) {
    assert.equal(count(x.html, ` id="decl-${d.name}"`), 1, `${x.id}: ${d.name}`);
    const home = text(x.html.slice(x.html.indexOf(` id="decl-${d.name}"`)));
    const L = d.src.split('\n');
    const parts = d.split === undefined ? [[d.start, Math.min(d.end, d.start + 1)], [d.end - 1, d.end]] : [[d.start, d.split], [d.split, d.end]];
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
