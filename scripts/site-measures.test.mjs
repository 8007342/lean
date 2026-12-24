// "How we measure progress" on the site: node --test scripts/site-measures.test.mjs (after node scripts/build-pages.mjs).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT } from './site-lib.mjs';
import { leanCounts } from './site-measures.mjs';

const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const W = JSON.parse(read('lean/measures.json'));
const html = (href) => read(`site${href}index.html`);

test('the group lists its three pages in the menu of every page, and is open on its own', () => {
  for (const href of ['/', '/fermat-margin/', ...W.pages.map((p) => p.href)]) {
    const menu = html(href).match(/<details class="menu"[\s\S]*?<\/nav><\/details>/)[0];
    for (const p of W.pages) assert.equal(menu.split(`href="${p.href}"`).length - 1, 1, `${href}: ${p.href}`);
  }
  for (const p of W.pages) assert.ok(html(p.href).includes(`href="${p.href}" aria-current="page"`), p.href);
});

test('the counts on the pages are those of the Lean files', () => {
  const n = leanCounts();
  assert.ok(n.colon.theorems >= 100 && n.lean.theorems >= 80, 'the models exist');
  assert.ok(html('/centicolon/').includes(`${n.colon.theorems} theorems and ${n.colon.examples} compiled examples`));
  assert.ok(html('/centilean/').includes(`has ${n.lean.theorems} theorems and ${n.lean.examples} compiled examples`));
});

test('CentiLEAN keeps its measured runs and gains what it is for, where it comes from, and the engine', () => {
  const h = html('/centilean/');
  for (const id of ['for', 'origin', 'engine', 'idea', 'review']) assert.ok(h.includes(` id="${id}"`), id);
  assert.match(h, /Erdős 1084/);
});

test('the words claim no more than Lean proves', () => {
  const s = JSON.stringify(W);
  assert.doesNotMatch(s, /\b(we guarantee|is guaranteed to|will be proved|proves that it works|solved|breakthrough)\b/i);
  assert.match(W.statement.proves, /if two things hold/);
  assert.ok(W.statement.doesnot.length >= 3, 'what it does not prove is said');
});
