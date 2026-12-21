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
