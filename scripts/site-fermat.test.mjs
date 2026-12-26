// The workbench "Fermat's margin" on the site: node --test scripts/site-fermat.test.mjs (after node scripts/build-pages.mjs).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, readdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT } from './site-lib.mjs';
import { inline, mdTable } from './site-fermat.mjs';

const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const W = JSON.parse(read('lean/fermat-margin.json'));
const S = JSON.parse(read('lean/FermatEra/status.json'));
const html = (href) => read(`site${href}index.html`);
const pages = (d = 'site') => readdirSync(join(ROOT, d)).flatMap((f) => {
  const p = `${d}/${f}`;
  return statSync(join(ROOT, p)).isDirectory() ? (f === 'blob' || f === 'art' ? [] : pages(p)) : (f.endsWith('.html') ? [p] : []);
});

test('every page of the site lists the workbench and all its pages in the menu', () => {
  for (const f of pages()) {
    const menu = read(f).match(/<details class="menu"[\s\S]*?<\/nav><\/details>/)?.[0] ?? '';
    assert.ok(menu.includes(`<summary>${W.title.replace('’', '’')} <span class="gn">`), `${f}: no workbench`);
    for (const p of W.pages) assert.equal(menu.split(`href="${p.href}"`).length - 1, 1, `${f}: ${p.href}`);
  }
});

test('the workbench group is open on its own pages and marks the current one', () => {
  for (const p of W.pages) {
    const h = html(p.href);
    assert.match(h, /<details class="grp bench" open>/, p.href);
    assert.ok(h.includes(`href="${p.href}" aria-current="page"`), p.href);
  }
});

test('the pages show the measured numbers of status.json', () => {
  const v = S.judges.vote;
  assert.ok(html('/fermat-margin/').includes(`<strong>${v.caught} of ${v.unfaithful}</strong> planted mistakes`));
  assert.ok(html('/fermat-margin/judges/').includes(`<strong>${v.caught} of ${v.unfaithful}</strong>`));
  assert.ok(html('/fermat-margin/checker/').includes(`${S.calibration.constants} pieces in all`));
  for (const s of S.library) assert.ok(html('/fermat-margin/library/').includes(`<code>${s.name}</code>`), s.name);
  assert.ok(html('/fermat-margin/').includes(`commit <code>${S.commit}</code>`));
});

test('no Lean source stands in the texts of the library, and an empty text is said to be empty', () => {
  const h = html('/fermat-margin/library/');
  for (const s of S.library) assert.doesNotMatch(s.says, /-\/|\/--|:=|\btheorem [a-zA-Z_]+ /, s.name);
  assert.equal(h.split('No description in the Lean file.').length - 1, S.library.filter((s) => !s.says).length);
  assert.ok(!h.includes('<td></td>'));
});

test('the second set of the judges has its own table', () => {
  const h = html('/fermat-margin/judges/'), C = S.judges_codex;
  const [first, second] = h.split('<h2 id="codex">');
  assert.equal(C.items, 40);
  assert.equal(S.judges.items, 39);
  for (const r of C.rows) assert.ok(second.includes(`<td>${r.caught} of ${r.unfaithful}</td><td>${r.faithful - r.passed} of ${r.faithful}</td><td>${r.abstain} of 40</td>`), r.judge);
  assert.ok(!first.includes('Time for 40'));
});

test('every statement of the library is covered by its fidelity checks, and Lean accepted them', () => {
  assert.equal(S.fidelity.accepted, true);
  for (const s of S.library) assert.deepEqual(s.gaps, [], s.name);
  assert.equal(S.calibration.passes, true);
});

test('the observations page has all 48 rows of the research file', () => {
  const t = mdTable(read('research/lean/fermat-observations.md'), 'Table 1. The 48 Observations');
  assert.equal(t.rows.length, 48);
  assert.equal(t.rows[47][0], 'XLVIII');
  assert.equal((html('/fermat-margin/observations/').match(/<tr>/g) ?? []).length >= 49, true);
});

test('the research markdown is escaped before it is formatted', () => {
  assert.equal(inline('**a** `b<c>` *d* <script>'), '<strong>a</strong> <code>b&lt;c&gt;</code> <em>d</em> &lt;script&gt;');
});

// Our own words. The observations table quotes history ("solved below", by Fermat), which is not a claim of ours.
test('the words of the workbench do not overclaim', () => {
  assert.doesNotMatch(read('lean/fermat-margin.json'), /\b(first proof|solved|settles|breakthrough|new result)\b/i);
});
