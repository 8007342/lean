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

// Clay's words, copied from the raw pages on 27 December 2026. Clay changes a page in place: read it again before a quote changes.
const CLAY = [
  // https://www.claymath.org/news/navier-stokes-announcement/, dated 11 September 2026
  'Today, CMI shares in the excitement of the global mathematical community as we contemplate the announcement that the Navier-Stokes problem has apparently been settled.',
  // https://www.claymath.org/news/millennium-prize-problems-update-2/, dated 23 December 2026
  'The announcement by Levent Alpöge on 20 November 2026 that a proof of the Riemann Hypothesis had been found and formally verified was a moment of enormous historic significance.',
  'The release on 19 December 2026 of a document proposing a solution to the Birch and Swinnerton-Dyer Conjecture, accompanied by a formal verification, is an event of comparable importance.',
  'The journey from these announcements to the required state of rigorous human understanding will undoubtedly be arduous.',
  'On 10 September 2026, CMI released a statement recognising the excitement surrounding the claims that the Navier-Stokes problem has been settled.',
  // the marks on the pages of the seven problems
  'Active', 'Unsolved', 'Solved',
];
const programme = JSON.parse(readFileSync(join(ROOT, 'lean/programme.json'), 'utf8'));

test('a prize page quotes Clay word for word, from Clay and not through Wikipedia', () => {
  let n = 0;
  for (const m of programme.problems) for (const t of [m.accepted].flat()) {
    assert.doesNotMatch(t, /Wikipedia quotes/, m.id);
    if (!/\bClay\b/.test(t)) continue;
    for (const [, q] of t.matchAll(/“([^”]+)”/g)) { n++; assert.ok(CLAY.some((c) => (/ /.test(c) ? c.includes(q) : c === q)), `${m.id}: “${q}” is not in the words copied from Clay`); }
    assert.ok(m.sources.some(([, u]) => u.startsWith('https://www.claymath.org/')), `${m.id}: no link to Clay`);
  }
  assert.ok(n >= 10);
});

test('the page on Birch and Swinnerton-Dyer says which part is claimed when, and that it is not checked', () => {
  const m = programme.problems.find((p) => p.id === 'bsd'), t = m.claimed.join(' ');
  assert.match(t, /rank statement/); assert.match(t, /one part of the full conjecture/); assert.match(t, /not checked/);
  assert.match([m.accepted].flat()[0], /^Not accepted\./);
});
