// "Nobody knows if a flow breaks down" left out a claim that does exist, of November 2026. So a text about these flows may say
// "nobody knows", "the open question" and the like only if the same text names that claim. "Not settled" is always allowed.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT } from './site-lib.mjs';

const SURE = /\b(?:nobody|no one) (?:yet )?knows\b|\bfamous (?:open|Millennium|question)|\bopen (?:prize |Millennium )?(?:question|part|problem)\b/i;
const SUBJECT = /\bflows?\b|\bfluid|Navier|enstrophy|steepness|gradient/i, CLAIM = /Buckmaster/;
/** The texts of a file: a line of JSON is one text, else a paragraph. What is wrong comes back. */
export const wrong = (path, src) => src.split(path.endsWith('.json') ? '\n' : /\n\s*\n/).filter((t) => SURE.test(t) && (SUBJECT.test(t) || /\/(?:ns-|NS\d)/.test(path)) && !CLAIM.test(t));
const files = (p) => { const full = join(ROOT, p); if (!existsSync(full)) return []; return statSync(full).isDirectory() ? readdirSync(full).filter((f) => !f.startsWith('.')).flatMap((f) => files(`${p}/${f}`)) : /\.(?:json|md|lean|mjs|dart)$/.test(p) && !/\.test\.mjs$/.test(p) ? [p] : []; };

test('a text about flows does not say that nobody knows, unless it names the claim of November 2026', () => {
  assert.equal(wrong('x.md', 'Nobody knows if a flow breaks down.').length, 1);
  assert.equal(wrong('x.json', '"In space this is the famous open question for a flow."').length, 1);
  assert.equal(wrong('x.md', 'Nobody knows if a flow breaks down. Alpöge and Buckmaster claimed one.').length, 0);
  assert.equal(wrong('x.md', 'Nobody knows if there are more such primes.\n\nA flow.').length, 0);
  const all = ['lean/problems.json', 'lean/themes.json', 'lean/programme.json', 'lean/findings.json', 'lean/graph-context.json', 'lean/review-guide.json', 'lean/questions.json', 'lean/explain', 'lean/human', 'lean/journal', 'lean/LeanBoard', 'research/lean', 'plan', 'scripts', 'lib'];
  for (const f of all.flatMap(files)) assert.deepEqual(wrong(f, readFileSync(join(ROOT, f), 'utf8')), [], f);
});

test('no reference is there twice: JSON keeps the last one and says nothing', () => {
  const names = [...readFileSync(join(ROOT, 'lean/explain/refs.json'), 'utf8').matchAll(/^  "([^"]+)": \{/gm)].map((m) => m[1]);
  assert.ok(names.length > 100); assert.deepEqual(names.filter((n, i) => names.indexOf(n) !== i), []);
});
