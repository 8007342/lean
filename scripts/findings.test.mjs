// The page /findings/, its data and the home page: every number has a source, the statistics come from the ranks, and
// nothing claims more than was shown. Run: node --test scripts/findings.test.mjs
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { days, elsewhereCounts, noneFound } from './site-findings.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const F = JSON.parse(read('lean/findings.json'));
const problems = JSON.parse(read('assets/problems.json')).problems;
// The committed pages: `node scripts/build-pages.mjs --check` says that they are up to date.
const page = read('site/findings/index.html'), home = read('site/index.html'), progress = read('site/progress/index.html');
const text = (h) => h.replace(/<(script|style)[\s\S]*?<\/\1>/g, ' ').replace(/<annotation[\s\S]*?<\/annotation>/g, ' ').replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ');

test('the search numbers follow from the ranks of the single questions', () => {
  const [head, ...rows] = read(F.search.stats.source).trim().split('\n').filter((l) => !l.startsWith('#')).map((l) => l.split('\t'));
  const col = (n) => head.indexOf(n);
  const count = (list, c, k) => list.filter((r) => /^\d+$/.test(r[col(c)]) && Number(r[col(c)]) <= k).length;
  const shared = rows.filter((r) => ['1', 'yes', 'true'].includes(r[col('shared')]));
  for (const [part, list] of [[F.search.stats.all, rows], [F.search.stats.shared, shared]]) {
    assert.equal(list.length, part.questions);
    for (const s of ['first', 'both']) {
      assert.equal(count(list, s, 1), part.search[s].n1);
      assert.equal(count(list, s, 10), part.search[s].n10);
      const [m, lo, hi] = part.search[s].top10;
      assert.ok(lo < m && m < hi && Math.abs(m - part.search[s].n10 / part.questions) < 1e-3);
    }
  }
  const hit = (r, c) => /^\d+$/.test(r[col(c)]) && Number(r[col(c)]) <= 10, p = F.search.stats.all.paired['first-both'].top10;
  assert.equal(rows.filter((r) => hit(r, 'both') && !hit(r, 'first')).length, p.gained);
  assert.equal(rows.filter((r) => hit(r, 'first') && !hit(r, 'both')).length, p.lost);
});

test('every published number and every result of ours names its source', () => {
  const sources = [...F.search.others, ...F.search.elsewhere, ...F.search.withProvers, ...F.prove.predictions, F.search.stats, F.speed];
  for (const s of sources) {
    assert.ok(s.source, JSON.stringify(s).slice(0, 80));
    if (/^https:/.test(s.source)) assert.ok(page.includes(s.source), s.source); else assert.ok(existsSync(join(ROOT, s.source.split('#')[0])), s.source);
  }
  for (const p of problems.filter((q) => q.check)) assert.match(F.references[p.id]?.[2] ?? '', /^https:\/\//, p.id);
});

test('what is not claimed stands on the findings and on the home page', () => {
  for (const h of [page, home]) {
    const t = text(h);
    assert.ok(t.includes('No new mathematics is claimed.'));
    if (!problems.some((p) => p.review)) assert.ok(t.includes('No person has reviewed these Lean statements for this project yet.'));
    for (const w of ['Known', 'Formalised here', 'Measured here']) assert.ok(t.includes(w), w);
    assert.doesNotMatch(t, /breakthrough|state[- ]of[- ]the[- ]art|\bthe first (Lean )?(proof|formalisation) of\b|we solved|revolution/i);
  }
  const t = text(page);
  for (const s of ['No Millennium problem is proved here.', 'We are behind the best.', 'Not that we can show.', 'What this does not show', 'does not mean that ours was the first']) assert.ok(t.includes(s), s);
  for (const p of F.prove.predictions.filter((x) => x.verdict === 'failed')) assert.ok(page.includes(p.got.slice(0, 20)), p.idea);
});

test('the sentence about proofs elsewhere counts every proof exactly once', () => {
  const words = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine', 'ten', 'eleven', 'twelve'];
  const total = (s) => [...s.matchAll(/For (\w+)(?: of them)? /g)].reduce((a, [, w]) => a + (words.includes(w) ? words.indexOf(w) : Number(w)), 0);
  const checked = problems.filter((p) => p.check);
  assert.equal(total(noneFound(problems)), checked.length);
  assert.equal(elsewhereCounts(problems).reduce((a, n) => a + n, 0), checked.length);
  // The same on the two pages, beside the number of proofs that each of them names.
  assert.ok(text(home).includes(`Here are ${checked.length} proofs`));
  for (const h of [home, page]) assert.ok(text(h).includes(noneFound(problems)));
  // Every kind has its own words, and a new kind without words stops the build.
  const as = (...kinds) => kinds.map((formal, i) => ({ ...checked[i], elsewhere: { formal } }));
  assert.equal(total(noneFound(as('exists', 'stronger', 'part', 'none', 'unknown'))), 5);
  assert.throws(() => noneFound(as('exists', 'new kind')), /in no group/);
});

test('the page says how old its numbers are, and the days come from the data', () => {
  assert.equal(days(['2026-12-27', '2026-12-23', '2026-12-27T10:00:00Z']), '23 and 27 December 2026');
  assert.equal(days(['2026-12-22', '2026-12-23', '2026-12-27']), '22, 23 and 27 December 2026');
  assert.equal(days(['2026-12-30', '2027-01-02']), '30 December 2026 and 2 January 2027');
  assert.equal(days(['2026-12-22']), '22 December 2026');
  const t = text(page), checked = problems.filter((p) => p.check), report = JSON.parse(read('lean/check-report.json'));
  assert.ok(t.includes(`the last full kernel check was on ${days([report.checkedAt])}`));
  assert.ok(t.includes(`the proofs of others on ${days(checked.map((p) => p.elsewhere.searched).filter(Boolean))}`));
  assert.ok(t.includes(`were measured on ${days([F.search, F.prove, F.speed].flatMap((x) => x.measured))}`));
  assert.doesNotMatch(t, /as of \d/i);
  // The notes behind the numbers name the same days.
  const [, month, a, b] = read(F.search.stats.source).match(/Runs of (\d{4}-\d\d)-(\d\d) and (\d\d)/);
  assert.deepEqual(F.search.measured, [`${month}-${a}`, `${month}-${b}`]);
  for (const s of F.speed.steps) {
    const row = read(F.speed.source).split('\n').find((l) => /^\| 20/.test(l) && l.includes(`| ${s.before} s | ${s.after} s`));
    assert.ok(row && F.speed.measured.includes(row.slice(2, 12)), s.name);
  }
});

test('all checked theorems are in the table and on the progress page', () => {
  for (const p of problems.filter((q) => q.check)) for (const h of [page, progress]) assert.ok(h.includes(`href="/p/${p.id}/"`), p.id);
  assert.ok(progress.includes('href="/findings/'));
  assert.ok(home.includes('href="/findings/"'));
});

test('the page works without scripts and loads nothing from elsewhere', () => {
  for (const [a] of page.matchAll(/<(?:script|img|link|iframe)\b[^>]*(?:src|href)="[^"]*"/g)) assert.doesNotMatch(a, /(src|href)="(https?:)?\/\//, a);
  assert.doesNotMatch(read('site/findings.css'), /url\(|@import/);
  for (const [, label] of page.matchAll(/role="img" aria-label="([^"]*)"/g)) assert.ok(label.length > 20);
});
