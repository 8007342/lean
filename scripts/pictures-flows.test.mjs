// node --test scripts/     The pictures about flows and functions of time: what they compute, what they refuse, and that they fit.
import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cardData } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { FLOWS, ball, disc, divergence, flows, powers, ratio, speeds, steep, timesIn, vorticity, wavePressure, waveSpin, zeroIn, zoomed } from './pictures/flows.mjs';
import { guide, lean } from './site-review.mjs';

const close = (a, b, e = 1e-5) => assert.ok(Math.abs(a - b) < e, `${a} and ${b}`), some = [[0.1, 0.27], [0.4, 0.9], [-0.3, 0.55]];
// Every card of a statement here that has such a picture: { id, n, p, text, svg }.
const drawn = guide().theorems.flatMap((t) => { const d = cardData(t.id), code = d && lean(t.id); return (d?.cards ?? []).flatMap((c, i) => (c.picture && Object.hasOwn(flows, c.picture.type) ? [{ id: t.id, n: i + 1, p: c.picture, text: c.lean.from === 'statement' ? code.claim : code.defs.find((x) => x.name === c.lean.from).body }] : [])); })
  .map((x) => ({ ...x, svg: cardPicture(x.p, x.text) }));
const leanOf = (id, n) => drawn.find((x) => x.id === id && x.n === n).text;

test('the flows in the pictures have the divergence and the vorticity that the captions give', () => {
  for (const [x, y] of some) {
    close(divergence(FLOWS.turn, x, y), 0); close(vorticity(FLOWS.turn, x, y), 2); close(divergence(FLOWS.spread, x, y), 2);
    close(divergence(FLOWS.eddy, x, y), 0); close(divergence(FLOWS.waves, x, y), 0); close(vorticity(FLOWS.waves, x, y), waveSpin(x, y));
    // The waves with their pressure solve the steady equations without friction: (v·∇)v = −∇p. The pictures say “velocity” and “pressure”.
    const h = 1e-5, [a, b] = FLOWS.waves(x, y), d = (f, i) => (f(x + (i ? 0 : h), y + (i ? h : 0)) - f(x - (i ? 0 : h), y - (i ? h : 0))) / (2 * h);
    for (const k of [0, 1]) close(a * d((p, q) => FLOWS.waves(p, q)[k], 0) + b * d((p, q) => FLOWS.waves(p, q)[k], 1), -d(wavePressure, k));
    for (const [i, j] of [[1, 0], [0, 1]]) { FLOWS.waves(x + i, y + j).forEach((v, k) => close(v, FLOWS.waves(x, y)[k])); close(wavePressure(x + i, y + j), wavePressure(x, y)); }
  }
});
test('integrals, powers of ℓ and energies are those of the cards', () => {
  const u = (r) => (1 - r * r) ** 2;
  close(disc((r) => u(r) ** 4), Math.PI / 9); close(disc((r) => u(r) ** 2), Math.PI / 5); close(disc((r) => (4 * r * (1 - r * r)) ** 2), 4 * Math.PI / 3); close(ratio(2), (1 / 9) / (4 * Math.PI / 15));
  // The same field multiplied by 10 needs the same C, and so does the same field half as wide: the claim has the right powers.
  close(1e4 * disc((r) => u(r) ** 4) / (1e2 * disc((r) => u(r) ** 2) * 1e2 * disc((r) => (4 * r * (1 - r * r)) ** 2)), ratio(2));
  assert.deepEqual([1, 2, 3].map((n) => zoomed(2, n)), [2, 1, 0.5]); assert.deepEqual(powers(leanOf('ns-scaling', 9)), [3, 3, 3, 3]);
  // The energy of the zoomed eddy in the plane, by a sum over a grid: ∫|ℓu(ℓx)|² is ∫|u|².
  const energy = (f, n = 400) => { let s = 0; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const [a, b] = f(2 * (i + 0.5) / n - 1, 2 * (j + 0.5) / n - 1); s += (a * a + b * b) * 4 / n ** 2; } return s; };
  close(energy(FLOWS.eddy), energy((x, y) => FLOWS.eddy(2 * x, 2 * y).map((v) => 2 * v)), 1e-4);
});
test('the sixth power in space: the integral, and only the powers that the Lean has', () => {
  let I = 1 / 3; for (let n = 1; n <= 12; n++) I *= (2 * n) / (2 * n + 3); // ∫₀¹ r²(1 − r²)ⁿ dr, by parts
  close(ball((r) => (1 - r * r) ** 12), 4 * Math.PI * I); const x = drawn.find((d) => d.id === 'ns-sobolev-six' && d.p.show === 'powers').svg;
  assert.match(x, new RegExp(`\\|u\\|⁶ gives about ${(4 * Math.PI * I).toFixed(2)}\\.`)); assert.doesNotMatch(x, /\|u\|[²⁴]/);
});
test('time 0 is in or out as the Lean says', () => {
  for (const [s, want] of [['∀ x, ∀ t ≥ 0, divergence (v · t) x = 0', 'in'], ['(Ici 0 ×ˢ univ)', 'in'], ['∀ t > 0, ∀ x, deriv', 'out'], ['∀ x, v x 0 = u₀ x', 'only'], ['∀ x, f x', null]]) assert.equal(zeroIn(s), want, s);
  const m = cardPicture({ type: 'timeaxis', rows: [['A', '∀ t > 0, P'], ['B', '∀ t ≥ 0, Q']] }, '∀ t > 0, P ∧ ∀ t ≥ 0, Q');
  assert.match(m, /<figcaption>A: every time after 0, but not time 0 itself\. B: time 0 and every later time\./); assert.equal(m.split('<circle class="out"').length, 2);
});
test('a set of times: the ends are read from the Lean, and an example of J is called one', () => {
  for (const [s, want] of [['PeriodicSolutionOn (Icc 0 T) nu', { to: 'T', last: true }], ['∀ t ∈ Ico 0 T, P', { to: 'T', last: false }], ["(Icc 0 T') nu", { to: "T'", last: true }], ['∀ x, ∀ t ∈ J, P', { J: true, last: true }], ['(univ ×ˢ J)', { J: true, last: true }], ['x i ∈ Ico (0 : ℝ) 1', null], ['∀ t ≥ 0, P', null]]) assert.deepEqual(timesIn(s), want, s);
  assert.match(cardPicture({ type: 'timeaxis', rows: [['v', 'PeriodicSolutionOn (Ico 0 T)'], ['w', 'NavierStokesExistenceAndSmoothnessPeriodic nu']] }, 'PeriodicSolutionOn (Ico 0 T) nu → NavierStokesExistenceAndSmoothnessPeriodic nu'), /v: the times from 0 to T, but not T itself\. w: time 0 and every later time\./);
  const draw = (rows, text) => cardPicture({ type: 'timeaxis', rows }, text), count = (m, s) => m.split(s).length - 1;
  const claim = "(hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p) : ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t", two = [['v and p', 'PeriodicSolutionOn (Ico 0 T)'], ["v' and p'", "PeriodicSolutionOn (Icc 0 T')"]];
  const m = draw(two, claim); assert.match(m, /<figcaption>v and p: the times from 0 to T, but not T itself\. v(?:'|&#39;) and p(?:'|&#39;): the times from 0 to T(?:'|&#39;), with T/); assert.equal(count(m, '<circle class="out"'), 1);
  assert.equal(count(draw([two[0]].map(([s, l]) => [s, l.replace('Ico', 'Icc')]), claim.replace('Ico', 'Icc')), '<circle class="out"'), 0);
  assert.throws(() => draw(two, claim.replace("T' > T", "T' > 0")), /“T' > T” is not in this Lean/); assert.throws(() => draw([['A', '∀ t ∈ J, P'], two[0]], `∀ t ∈ J, P ${claim}`), /does not stand beside T/);
  const def = 'structure PeriodicSolutionOn (J : Set ℝ) : ∀ x, ∀ t ∈ J, derivWithin (v x ·) J t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x\n ∀ x, v x 0 = u₀ x\n ∀ t ∈ J, IsOnePeriodic (v · t)\n ∀ t ∈ J, IsOnePeriodic (p · t)';
  assert.match(draw([['the equation', '∀ x, ∀ t ∈ J, derivWithin'], ['v = u₀', '∀ x, v x 0 = u₀ x']], def), /The equation: every time in J\. v = u₀: time 0 only\. The thick line is an example of J\. It may be another set of times\./);
  const sets = cardPicture({ type: 'timeaxis', sets: true }, def); assert.match(sets, /J may also be another set of times/); assert.equal(count(sets, '<circle class="out"'), 1); assert.throws(() => cardPicture({ type: 'timeaxis', sets: true }, claim), /“\(J : Set ℝ\)” is not in this Lean/);
  const left = cardPicture({ type: 'terms', show: 'left' }, def); assert.equal(count(left, '<rect'), 4, 'no box for a force'); assert.doesNotMatch(left, /outside/);
  const tile = (show, text) => cardPicture({ type: 'tiles', show }, text).match(/<figcaption>(.*?),? in the plane/)[1];
  assert.equal(tile('solution', def), 'An example at one time in J'); assert.equal(tile('flow', claim), 'An example at one time t with 0 ≤ t &lt; T'); assert.equal(tile('flow', claim.replace('Ico', 'Icc')), 'An example at one time t with 0 ≤ t ≤ T');
  assert.equal(tile('solution', leanOf('ns-clay-definitions', 14)), 'An example at one time', 'Clay’s own definition has all times');
});
test('steepness is not speed: both are computed from the field that is drawn', () => {
  for (const [x, y] of some) { close(steep(FLOWS.wind, x, y), 0); close(steep(FLOWS.shear, x, y), 2); close(steep(FLOWS.turn, x, y), 1); close(steep(FLOWS.spread, x, y), 1); }
  assert.deepEqual(speeds(FLOWS.wind, 0.5), [3, 3]); assert.deepEqual(speeds(FLOWS.shear, 0.5), [0, 1]);
  const L = leanOf('ns-space-slow', 14), m = cardPicture({ type: 'flow', f: 'steep' }, L), cap = m.match(/<figcaption>(.*)</)[1], words = [...m.matchAll(/<text[^>]*>([^<]*)</g)].map((x) => x[1]);
  assert.deepEqual(words, ['speed 3', 'size of derivative 0', 'speed 0 to 1', 'size of derivative 2']); assert.match(cap, /squares of the two sizes are 0 and 4\./);
  // The arrows as drawn: 25 equal ones, then rows that differ. An arrow is 7 for speed 1, and the shear is 0 in the middle row.
  const long = [...m.matchAll(/d="M(\S+) (\S+) L(\S+) (\S+) M/g)].map(([, a, b, c, d]) => [Number(c) - Number(a), Number(d) - Number(b)]); assert.equal(long.length, 45);
  for (const [a, b] of long.slice(0, 25)) { close(a, 21, 0.11); close(b, 0); } assert.deepEqual([...new Set(long.slice(25).map((v) => Math.round(v[0] * 5) / 5))].sort((a, b) => a - b), [-5.6, -2.8, 2.8, 5.6]);
  assert.throws(() => cardPicture({ type: 'flow', f: 'steep' }, L.replace('‖fderiv ℝ u₀ x‖', '‖u₀ x‖')), /not in this Lean/);
  const start = cardPicture({ type: 'tiles', show: 'start' }, leanOf('ns-space-slow', 12)); assert.match(start, /This flow is smooth, and its divergence is 0\. The card is about such flows in space\./); assert.throws(() => cardPicture({ type: 'tiles', show: 'start' }, 'InitialVelocityCondition u₀'), /not in this Lean/);
  assert.doesNotMatch(cardPicture({ type: 'tiles', show: 'start' }, leanOf('ns-space-slow', 5)), /The card is about/);
});
test('a picture is refused where the Lean is another one', () => {
  const claim = leanOf('ns-scaling', 9), other = (from, to) => { assert.ok(claim.includes(from)); return claim.replace(from, to); };
  const cases = [
    [{ type: 'terms', show: 'scale' }, other('l ^ 2 * p (l', 'l ^ 3 * p (l'), /different powers of ℓ, 3, 3, 3, 4/], [{ type: 'terms', show: 'scale' }, other('fun t x => l • u (l ^ 2 * t)', 'fun t x => l • u (l ^ 3 * t)'), /not in this Lean/],
    [{ type: 'energy', show: 'zoom' }, other('l ^ (2 - (n : ℤ))', 'l ^ (3 - (n : ℤ))'), /“l \^ \(2 - \(n : ℤ\)\)” is not in this Lean/], [{ type: 'flow', f: 'zoom' }, 'x', /is not in this Lean/], [{ type: 'flow', f: 'xy' }, 'x', /"f" is xy, not one of/], [{ type: 'flow', f: 'constructor' }, 'x', /not one of/],
    [{ type: 'flow', f: 'turn' }, 'fderiv ℝ v x (EuclideanSpace.single 1 1) 0 - fderiv ℝ v x (EuclideanSpace.single 0 1) 1', /not in this Lean/], [{ type: 'tiles', show: 'solution' }, '∀ t ≥ 0, IsOnePeriodic (v · t)', /IsOnePeriodic \(p · t\)/],
    [{ type: 'matrix', a: [[1, 0], [0, 5]] }, '(fderiv ℝ v x).trace ℝ (Space n)', /off the diagonal/], [{ type: 'matrix', a: [[1, 2]] }, '(fderiv ℝ v x).trace ℝ (Space n)', /2 or 3 rows/], [{ type: 'matrix' }, '', /needs a/],
    [{ type: 'timeaxis' }, '', /needs "rows"/], [{ type: 'timeaxis', rows: [['A', 'f x']] }, 'f x', /does not say what happens at time 0/], [{ type: 'timeaxis', rows: [['A', 't ≥ 0']] }, 't > 0', /“t ≥ 0” is not in this Lean/],
    [{ type: 'shared' }, leanOf('ns-periodic-uniqueness', 10).replace('nu u₀ f w q', 'nu u₁ f w q'), /the same first three things/], [{ type: 'blowup', show: 'T' }, 'a / (1 - a * t)', /HasDerivWithinAt/], [{ type: 'profile', show: 'ratio' }, '∀ u, ∃ C : ℝ', /∃ C : ℝ, ∀ u/],
  ];
  for (const [p, text, why] of cases) assert.throws(() => cardPicture(p, text), why, JSON.stringify(p));
});
test('each picture says in words what it shows, uses known colours only, and stays inside its frame', () => {
  assert.ok(drawn.length > 50, `${drawn.length} pictures`);
  assert.deepEqual([...new Set(drawn.map((x) => x.p.type))].sort(), Object.keys(flows).sort(), 'every type is on a card');
  for (const { id, n, svg } of drawn) {
    const name = `${id}, card ${n}`, [, w, h] = svg.match(/viewBox="0 0 (\S+) (\S+)"/).map(Number);
    assert.match(svg, /aria-label="[^"]{20,}"/, name); assert.doesNotMatch(svg, /NaN|undefined|Infinity|null/, name); assert.ok(w <= 320, `${name}: a phone shows 320`);
    for (const c of svg.match(/<figcaption>([\s\S]*)<\/figcaption>/)[1].split(/(?<=[.?!])\s+/)) assert.ok(c.split(/\s+/).length <= 25, `${name}: ${c}`);
    for (const [, c] of svg.matchAll(/class="([^"]+)"/g)) for (const k of c.split(' ')) assert.ok(['pic', 'line', 'strong', 'dash', 'in', 'out', 'hit', 'off', 'num', 'big', 'dot'].includes(k), `${name}: ${k}`);
    assert.doesNotMatch(svg, /fill="|stroke="|style="|#[0-9a-f]{3}/, `${name}: colours come from the page, so dark works`);
    for (const [, x, y, side, s] of svg.matchAll(/<text x="([^"]+)" y="([^"]+)" text-anchor="(\w+)"[^>]*>([^<]*)</g)) { // about 7.4 units for a letter
      const long = [...s].length * 7.4, left = side === 'start' ? +x : side === 'end' ? x - long : x - long / 2; assert.ok(left >= -4 && left + long <= w + 4 && y > 8 && y <= h, `${name}: “${s}” leaves the picture`);
    }
    for (const [, d] of svg.matchAll(/<path class="[^"]*" d="([^"]+)"/g)) for (const [, x, y] of d.matchAll(/[ML ]?(-?[\d.]+) (-?[\d.]+)/g)) assert.ok(x >= -1 && x <= w + 1 && y >= -1 && y <= h + 1, `${name}: a line leaves the picture at ${x}, ${y}`);
  }
});
