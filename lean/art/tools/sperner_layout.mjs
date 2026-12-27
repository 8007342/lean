// node lean/art/tools/sperner_layout.mjs     Writes lean/art/mathlib-sperner/layout.json: the studs and doors of the hero, computed and checked.
// The big triangle has 4 small sides on each edge: 15 points (i, j, k) with i + j + k = 4, and 16 small tiles.
import { mkdirSync, writeFileSync } from 'node:fs';
const N = 4, NAMES = ['red', 'teal', 'yellow'], id = (p) => p.join('');
const points = []; for (let i = N; i >= 0; i--) for (let j = N - i; j >= 0; j--) points.push([i, j, N - i - j]);
const add = (p, a, b) => { const q = [...p]; q[a]++; q[b]--; return q; }, ok = (p) => p.every((x) => x >= 0);
const tiles = [];
for (const p of points) {
  const up = [p, add(p, 1, 0), add(p, 2, 0)], down = [p, add(p, 1, 0), add(p, 1, 2)]; // one tile that points up, one that points down
  for (const t of [up, down]) if (t.every(ok)) tiles.push(t.map(id));
}
if (points.length !== 15 || tiles.length !== 16) throw new Error('wrong grid');
let seed = 7; const rnd = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
const door = (c, a, b) => c[a] !== c[b] && c[a] !== 2 && c[b] !== 2; // a side with one red and one teal stud
const sides = (t) => [[t[0], t[1]], [t[1], t[2]], [t[0], t[2]]], same = (x, y) => [...x].sort().join() === [...y].sort().join();
for (let n = 0; n < 1e6; n++) {
  // Sperner's rule: a point may have colour c only if its c-th number is not 0. So a corner has its own colour, a side the colours of its two ends.
  const c = Object.fromEntries(points.map((p) => { const may = [0, 1, 2].filter((x) => p[x] > 0); return [id(p), may[Math.floor(rnd() * may.length)]]; }));
  const full = tiles.filter((t) => new Set(t.map((x) => c[x])).size === 3);
  if (full.length % 2 !== 1) throw new Error('Sperner says that this cannot happen');
  if (full.length !== 3) continue;
  // Walk in through a door on the red–teal edge of the big triangle, and on through doors.
  const outer = tiles.flatMap((t) => sides(t).filter((s) => s.every((x) => x[2] === '0') && door(c, ...s)).map((s) => [t, s]));
  for (const [t0, s0] of outer) {
    const walk = [t0]; let t = t0, s = s0;
    for (;;) {
      const out = sides(t).find((x) => !same(x, s) && door(c, ...x)); if (!out) break;
      const next = tiles.find((u) => u !== t && sides(u).some((x) => same(x, out))); if (!next) { t = null; break; }
      walk.push(next); t = next; s = out;
    }
    if (!t || walk.length < 4) continue;
    if (!full.includes(t)) throw new Error('the walk must end in a tile with three colours');
    mkdirSync('lean/art/mathlib-sperner', { recursive: true });
    writeFileSync('lean/art/mathlib-sperner/layout.json', `${JSON.stringify({
      about: 'Made by lean/art/tools/sperner_layout.mjs. A point ijk has i + j + k = 4 and lies at (i·red corner + j·teal corner + k·yellow corner) / 4.',
      studs: Object.fromEntries(Object.entries(c).map(([k, v]) => [k, NAMES[v]])), tiles, tilesWithThreeColours: full, macronStandsIn: t, threadEntersThroughSide: s0, threadWalk: walk,
    }, null, 1)}\n`);
    console.log(`${full.length} tiles with three colours, a walk through ${walk.length} tiles`); process.exit(0);
  }
}
throw new Error('none found');
