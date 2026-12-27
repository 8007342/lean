// The pages that answer a question: node --test scripts/site-questions.test.mjs
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { read, set, themes, programme } from './site-lib.mjs';
import { questionPage, rich } from './site-questions.mjs';

const { pages } = JSON.parse(read('lean/questions.json'));
const page = (id) => pages.find((q) => q.id === id);

test('marks become links and bold words, and nothing else gets through', () => {
  assert.equal(rich('**a** [b](/p/x/) [c](https://d.org/e) <i>'), '<strong>a</strong> <a href="/p/x/">b</a> <a href="https://d.org/e">c</a> &lt;i&gt;');
  assert.equal(rich('[x](javascript:y)'), '[x](javascript:y)');
});

test('every part of a page is drawn, with no mark left over', () => {
  set({ problems: [], themes: themes(), programme: programme(), human: { read: 0, of: 0 }, pages: [] });
  for (const q of pages) {
    const html = questionPage(q);
    for (const s of q.sections) assert.ok(html.includes(`<h2 id="${s.id}">`), s.id);
    assert.doesNotMatch(html.slice(html.indexOf('<main')), /\*\*|\]\(/);
    for (const s of q.sections) for (const r of s.table?.rows ?? []) assert.equal(r.length, s.table.head.length);
  }
});

test('the page on flows and P vs NP keeps its limits', () => {
  const s = JSON.stringify(page('flows-and-calculation'));
  assert.match(s, /We know of no theorem that connects them/);
  assert.match(s, /Nothing here shows that a question about flows is in NP/);
  assert.match(s, /Our repeating box", "yes"|"Our repeating box","yes"/);
  assert.match(s, /is not settled/);
  assert.doesNotMatch(s, /breakthrough|for the first time|step towards|(?:suggests|hints|evidence) that P/i);
});
