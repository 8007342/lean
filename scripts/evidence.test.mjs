// node --test scripts/   (run `node scripts/build-pages.mjs` first)
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { ROOT, REPO, day } from './site-lib.mjs';
import { trust } from './build-pages.mjs';
import { bestLinks, evidence, graphSlot, hooks, trustBox } from './site-evidence.mjs';

const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const json = (p) => JSON.parse(read(p));
const problems = json('assets/problems.json').problems;
const modules = Object.fromEntries(json('lean/problems.json').problems.map((p) => [p.id, p.module]));
const theorems = problems.filter((p) => modules[p.id]);
const [history, records, repeats] = ['history', 'records', 'repeats'].map((f) => json(`lean/journal/evidence/${f}.json`));
const page = (id) => read(`site/p/${id}/index.html`);
const section = (html, id) => html.match(new RegExp(`<section id="${id}">[\\s\\S]*?(?=<section id=|</main>)`))?.[0] ?? '';
const text = (html) => html.replace(/<[^>]+>/g, '');

test('every theorem page has the parts a newcomer needs, in this order', () => {
  for (const p of theorems) {
    const at = ['class="lead"', '<section id="result">', '<section id="statement">', '<section id="proof">', '<section id="evidence">', '<section id="lean">'].map((x) => page(p.id).indexOf(x));
    assert.ok(at.every((x, i) => x > 0 && (i === 0 || x > at[i - 1])), `${p.id}: ${at}`);
  }
});
test('the box on trust gives the fingerprints, axioms, date and versions, and says what nobody has checked', () => {
  for (const p of theorems) {
    const box = section(page(p.id), 'result');
    const file = `lean/LeanBoard/Statements/${modules[p.id]}.lean`;
    assert.ok(box.includes(createHash('sha256').update(read(file)).digest('hex')), `${p.id}: fingerprint of the statement`);
    for (const [, d] of read(file).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)) assert.ok(box.includes(createHash('sha256').update(read(`lean/LeanBoard/Defs/${d}.lean`)).digest('hex')), `${p.id}: ${d}`);
    assert.ok(box.includes(`${REPO}/blob/main/${file}`), p.id);
    assert.equal(box.includes('leanchecker'), p.check?.level === 'kernel-checked', p.id);
    assert.ok(box.includes('class="origin o-known"') && box.includes('class="origin o-here"'), p.id);
    if (!p.review) { assert.match(box, /What nobody has checked/); assert.match(box, /No human has proof-read this yet\./); }
    assert.match(box, /Check it at: <a href="https:|We have not linked a paper or a page that states it yet/, p.id);
  }
});
test('a problem without a passed check is never shown as replayed', () => {
  for (const level of [undefined, 'has-sorry', 'unfinished', 'stale', 'rejected']) {
    const p = { ...theorems[0], check: level && { ...theorems[0].check, level, reason: 'r' } };
    assert.doesNotMatch(trustBox(p, modules[p.id], trust({ ...p, module: modules[p.id] })), /Replayed|leanchecker|accepted a proof/);
  }
});
test('"searched on" is shown when a search has a date, and only then', () => {
  const p = theorems[0], box = (searched) => trustBox({ ...p, elsewhere: { ...p.elsewhere, searched } }, modules[p.id], trust(p));
  assert.ok(box('2026-12-23').includes(`Searched on ${day('2026-12-23')}.`));
  assert.doesNotMatch(box(undefined), /Searched on/);
});
test('papers and registries come before code', () => {
  const links = [{ url: 'https://github.com/x' }, { url: null }, { url: 'https://example.com/' }, { url: 'https://doi.org/10.1/x' }];
  assert.deepEqual(bestLinks(links).map((l) => l.url), ['https://doi.org/10.1/x', 'https://github.com/x', 'https://example.com/']);
});
test('every theorem has its dates from git, and they agree with the check report', () => {
  for (const p of theorems) {
    const h = history[p.id];
    assert.ok(h?.statement && h.locked && h.parts.length, `${p.id}: run node scripts/site-evidence.mjs`);
    if (p.check?.level === 'kernel-checked') { assert.equal(h.levels.at(-1).level, 'kernel-checked', p.id); assert.ok(h.parts.every(Boolean), p.id); }
    const s = section(page(p.id), 'evidence');
    for (const c of [h.statement, h.locked, ...h.parts.filter(Boolean)]) assert.ok(s.includes(`${REPO}/commit/${c.commit}`), `${p.id}: ${c.commit}`);
    const together = h.parts.every((x) => x?.commit === h.statement.commit);
    assert.equal(s.includes('cannot show that the statement was fixed before the proof'), together, p.id);
  }
});
test('a page says what was not recorded, and does not fill the gap', () => {
  for (const p of theorems) {
    const s = section(page(p.id), 'evidence');
    assert.ok(records[p.id], p.id);
    const told = page(p.id).includes('<section id="process">');
    if (!told || records[p.id].missing.length) assert.match(s, /No record was kept of:/, p.id);
    if (!told) assert.match(s, /A journal of the attempts/);
    for (const k of records[p.id].kept) if (k.from) assert.ok(existsSync(join(ROOT, k.from)), k.from);
  }
  assert.match(evidence({ id: 'unknown' }, { story: false, blob: () => '' }), /have not been collected yet/);
});
test('the blind repeats have the same statement as ours, no gaps, and their limits beside them', () => {
  const files = Object.values(repeats).flatMap((r) => r.runs.map((x) => x.file));
  assert.equal(files.length, 14);
  assert.deepEqual([...files].sort(), readdirSync(join(ROOT, 'lean/journal/blind')).filter((f) => f.endsWith('.lean')).sort());
  const flat = (s) => s.replace(/\s+/g, ' ');
  for (const [id, r] of Object.entries(repeats)) {
    const stmt = read(`lean/LeanBoard/Statements/${modules[id]}.lean`).match(/\n(theorem [\s\S]*?):= by\n {2}sorry/)[1];
    for (const x of r.runs) {
      const src = read(`lean/journal/blind/${x.file}`);
      assert.ok(flat(src).includes(flat(stmt)), `${x.file}: another statement`);
      assert.doesNotMatch(src, /\bsorry\b|native_decide|^axiom |skipKernelTC/m, x.file);
      assert.equal(src.trimEnd().split('\n').length, x.lines, x.file);
      assert.ok(x.refused < x.checks);
    }
    const s = section(page(id), 'evidence');
    assert.match(s, /Nothing about the statement\./); assert.match(s, /in textbooks, and the model may know proofs/); assert.match(s, /did not replay them with leanchecker/);
    assert.match(s, /class="origin o-measured"/);
  }
});
test('a run told step by step agrees with its measurements', () => {
  for (const d of ['zeta-classical-zero-free', 'mertens-third']) {
    const { steps } = json(`lean/journal/${d}/steps.json`);
    const { measured } = json(`lean/journal/${d}/run.json`);
    const spans = read(`lean/journal/${d}/spans.jsonl`).trim().split('\n').map((l) => JSON.parse(l)).filter((s) => s.name === 'lean.prove');
    spans.forEach((s, i) => {
      const { attempts } = steps.find((x) => x.lemma === s.attributes.lemma);
      assert.equal(attempts.length, s.attributes.compile_attempts);
      assert.equal(attempts.length, measured.checks[i]);
      assert.equal(attempts.filter((a) => !a.ok).length, measured.refused[i]);
      assert.ok(attempts.at(-1).ok);
      assert.equal((Date.parse(s.end) - Date.parse(s.start)) / 1000, measured.agent_seconds[i]);
      assert.equal(s.attributes.tokens_total, measured.tokens_total[i]);
    });
  }
});
test('no evidence claims more than it has', () => {
  for (const p of theorems) assert.doesNotMatch(text(section(page(p.id), 'evidence') + section(page(p.id), 'process')), /\b(breakthrough|first proof|new theorem|never been|proves that the statement)\b/i, p.id);
});
test('the places for the graph and the review badge are empty until someone fills them', () => {
  const p = theorems[0], before = { ...hooks };
  Object.assign(hooks, { localGraph: null, reviewBadge: null });
  assert.equal(graphSlot(p), '');
  assert.doesNotMatch(trustBox(p, modules[p.id], trust(p)), /\/review\//);
  Object.assign(hooks, { localGraph: (x) => `<figure>${x.id}</figure>`, reviewBadge: () => '<span>Needs quick human review!</span>' });
  assert.equal(graphSlot(p), `<figure>${p.id}</figure>`);
  assert.match(trustBox(p, modules[p.id], trust(p)), new RegExp(`<a href="/review/#${p.id}"><span>Needs quick human review!`));
  Object.assign(hooks, before);
});
