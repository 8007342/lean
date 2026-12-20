// node --test scripts/
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { trust } from './build-pages.mjs';

const levels = [undefined, 'kernel-checked', 'has-sorry', 'extra-axioms', 'rejected', 'stale'];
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
