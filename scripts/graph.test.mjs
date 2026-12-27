// The graph page: its data agrees with the proofs, its lines are honest, and it works without JavaScript.
import test from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT, read, set, themes, programme, shell, esc, contrast, proofFiles, SURFACES } from './site-lib.mjs';
import { build, drawn, graphPage, layout, localGraph, reduce } from './site-graph.mjs';

const { problems } = JSON.parse(read('assets/problems.json'));
const modules = Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module]));
const graph = JSON.parse(read('lean/graph.json'));
set({ problems, themes: themes(), programme: programme(), counts: {} });
const { theorems, nodes, ctx, groups } = build({ problems, modules });
const html = graphPage(shell);
const STALE = 'lean/graph.json is older than the proofs: run lua tools/graph/make.lua';

test('the data was made from the proofs as they are now', () => {
  const now = {};
  const all = ['Proofs', 'Defs'].flatMap((dir) => readdirSync(join(ROOT, 'lean/LeanBoard', dir), { recursive: true }).filter((f) => f.endsWith('.lean')).map((f) => `LeanBoard/${dir}/${f}`));
  // A proof may also import files of its own outside Proofs/, as Sperner does.
  const more = Object.values(modules).filter(Boolean).flatMap(proofFiles).map((f) => f.replace('lean/', ''));
  for (const f of new Set([...all, ...more])) {
    const s = readFileSync(join(ROOT, 'lean', f));
    now[f] = createHash('sha1').update(`blob ${s.length}\0`).update(s).digest('hex');
  }
  assert.deepEqual(graph.files, now, STALE);
  assert.equal(theorems.length, Object.values(modules).filter(Boolean).length, STALE);
});

test('every use that Lean recorded among our theorems is on the page, and no other', () => {
  const key = new Map([...nodes.values()].filter((n) => n.data).map((n) => [n.data.key, n]));
  for (const d of graph.declarations) for (const u of d.uses) {
    const [a, b] = [key.get(d.key), key.get(u)];
    assert.ok((b.kind === 'def' ? a.defs : a.uses).includes(b), `${d.key} uses ${u}`);
  }
  for (const a of nodes.values()) for (const b of a.uses) assert.ok(a.data.uses.includes(b.data.key) || a.defs.some((d) => d.data.uses.includes(b.data.key)), `${a.id} -> ${b.id}`);
});

test('the known chain: Mertens 3 uses Mertens 2, which uses Mertens 1', () => {
  const [one, two, three] = ['mertens-first', 'mertens-second', 'mertens-third'].map((id) => nodes.get(id));
  assert.ok(three.uses.includes(two) && two.uses.includes(one));
});

test('no line of logic reaches a line of context, and what the context says about proofs is true', () => {
  for (const n of nodes.values()) for (const u of [...n.uses, ...n.mathlib]) assert.notEqual(u.kind, 'context');
  const under = (n, seen = new Set()) => { for (const u of n.uses) if (!seen.has(u)) { seen.add(u); under(u, seen); } return seen; };
  assert.ok(!under(nodes.get('zeta-zero-free-region')).has(nodes.get('zeta-classical-zero-free')) && !under(nodes.get('zeta-classical-zero-free')).has(nodes.get('zeta-zero-free-region')));
  assert.ok(!under(nodes.get('ns-sobolev-six')).has(nodes.get('loomis-whitney')));
  for (const e of ctx.edges) assert.ok(e.why.length > 30, `${e.from} -> ${e.to} needs a reason`);
  assert.match(html, /This is no proof of anything/);
  assert.match(html, /no person has reviewed the Lean statements yet/);
  assert.match(html, /Nothing here proves them, or part of them/);
});

test('a line is left out only when a longer way of logic says the same', () => {
  const l = (a, b, kind = 'logic') => ({ a, b, kind });
  assert.deepEqual(reduce([l(0, 1), l(1, 2), l(0, 2)], 3), [l(0, 1), l(1, 2)]);
  assert.equal(reduce([l(0, 1, 'context'), l(1, 2), l(0, 2)], 3).length, 3);
});

test('boxes never overlap', () => {
  const items = Array.from({ length: 14 }, (_, i) => ({ w: 100 + (i % 3) * 20, h: 30 + (i % 4) * 10, context: i === 13 }));
  const edges = [[0, 1], [0, 2], [0, 9], [1, 3], [1, 4], [2, 5], [3, 6], [4, 6], [6, 7], [7, 8], [0, 10], [2, 11], [5, 12]].map(([a, b]) => ({ a, b, kind: 'logic' })).concat({ a: 13, b: 6, kind: 'context' });
  for (const cap of [1, 2, 4]) {
    const { boxes, W, H } = layout(items, edges, { cap });
    boxes.forEach((p, i) => {
      assert.ok(p.x >= 0 && p.x + p.w <= W && p.y + p.h <= H);
      boxes.forEach((q, j) => { if (i < j) assert.ok(p.x + p.w <= q.x + 0.2 || q.x + q.w <= p.x + 0.2 || p.y + p.h <= q.y || q.y + q.h <= p.y, `${cap}: ${i} and ${j}`); });
    });
    for (const e of edges) assert.ok(boxes[e.a].y + boxes[e.a].h < boxes[e.b].y);
  }
});

test('the page works without JavaScript: every link on it leads to a box or a note', () => {
  const ids = [...html.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]);
  assert.equal(new Set(ids).size, ids.length, 'an id is used twice');
  for (const [, a] of html.matchAll(/href="#([^"]+)"/g)) assert.ok(ids.includes(a), a);
  for (const n of nodes.values()) if (n.kind !== 'def') assert.ok(ids.includes(esc(n.id)), n.id);
  assert.doesNotMatch(html, /(?:src|srcset)="https?:/);
  assert.ok(statSync(join(ROOT, 'site/graph.js')).size < 15000);
});

test('each theorem is in the picture of its subject', () => {
  assert.deepEqual(groups.map((g) => g.title), themes().groups.map((g) => g.title).filter((t) => html.includes(`>${esc(t)}</h3>`)));
  const over = html.slice(html.indexOf('id="overview"'), html.indexOf('id="walk"'));
  for (const t of theorems) assert.ok(over.includes(`data-n="${t.id}"`), t.id);
});

test('Mathlib links are pinned to the version that the proofs use', () => {
  assert.equal(graph.lean, read('lean/lean-toolchain').trim().split(':')[1]);
  for (const n of nodes.values()) if (n.kind === 'mathlib') assert.match(n.href, new RegExp(`^https://github\\.com/leanprover-community/mathlib4/blob/${graph.mathlib.replaceAll('.', '\\.')}/Mathlib/[\\w/]+\\.lean#L\\d+-L\\d+$`));
});

test('the lines of a map have names that work without colour and in a screen reader', () => {
  for (const s of [localGraph('p-in-np'), localGraph('reduction-to-p'), graphPage((x) => x.body)]) {
    assert.match(s, /<strong>Solid line: logic\.<\/strong>/);
    assert.match(s, /<strong>Dotted line: context\.<\/strong>/);
    assert.doesNotMatch(s, /A line like this/);
  }
});

test('the small map links to the declarations of its own page', () => {
  const s = localGraph('mertens-third');
  assert.match(s, /href="#decl-abs_logCorr_le"/);
  assert.match(s, /href="\/p\/mertens-second\/"/);
  assert.match(s, /href="\/graph\/#mertens-third"/);
  assert.match(localGraph('mathlib-sperner'), /href="#decl-sperner_parity"/);
  assert.equal(localGraph('no-such-problem'), '');
});

test('a proof with hundreds of lemmas is drawn by its main steps, and every line stands for a way in the proof', () => {
  for (const t of ['ns-plane-global', 'ns-space-short-time', 'ns-space-continuation'].map((id) => nodes.get(id)).filter(Boolean)) {
  const d = drawn(t);
  assert.ok(d.left > 50 && d.boxes.length < 40, `${t.id}: ${d.boxes.length} boxes`);
  const under = (n, seen = new Set()) => { for (const u of n.uses) if (!seen.has(u)) { seen.add(u); under(u, seen); } return seen; };
  for (const n of d.boxes) if (n.p === t.p) for (const u of d.uses(n)) assert.ok(under(n).has(u) && d.boxes.includes(u), `${n.id} -> ${u.id}`);
  assert.match(localGraph(t.id), /draws only the lemmas that an explanation names/);
  }
  assert.equal(drawn(nodes.get('mathlib-sperner')).left, 0);
});

test('text on the tinted boxes keeps its contrast', () => {
  const css = read('site/site.css'), pick = (n, i) => [...css.matchAll(new RegExp(`--${n}:(#\\w+)`, 'g'))][i][1].replace(/^#(.)(.)(.)$/, '#$1$1$2$2$3$3');
  const mix = (a, b, k) => `#${[1, 3, 5].map((i) => Math.round(parseInt(a.slice(i, i + 2), 16) * k + parseInt(b.slice(i, i + 2), 16) * (1 - k)).toString(16).padStart(2, '0')).join('')}`;
  for (const [i, mode] of ['light', 'dark'].entries()) for (const c of ['yes', 'link']) {
    assert.ok(contrast(pick('soft', i), mix(pick(c, i), pick('bg', i), 0.09)) >= 4.5, `${mode} ${c}`);
    assert.ok(contrast(pick(c, i), SURFACES[mode][0]) >= 3);
  }
});
