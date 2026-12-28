// The page /graph/: what each theorem here rests on, and what it belongs to. Also localGraph(id), a small map for a problem page.
//
// The lines of logic come from Lean (lean/graph.json, written by tools/graph/make.lua). The lines of context are written by
// hand in lean/graph-context.json. The page keeps the two apart: solid for logic, dotted for context.
// Subjects and their order come from lean/themes.json, so the page follows them without an edit here.
//
// Every node has one <article>. Without JavaScript the page lists them all, and the maps link to them. With it, site/graph.js
// shows one map, and the article of the chosen node beside it.
import { existsSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT, read, esc, day, get, themes, programme, landmarks, status, origin, ownerOf, picture, pictures, proofFiles } from './site-lib.mjs';
import { declarations, distinct, math } from './proof-page.mjs';
import { createHash } from 'node:crypto';

const DOCS = (t, v) => `https://github.com/leanprover-community/mathlib4/blob/${v}/${t.module.replace(/\./g, '/')}.lean#L${t.line}-L${t.last}`;
const plural = (n, w, ws = `${w}s`) => `${n} ${n === 1 ? w : ws}`;

// ---- the data, joined ------------------------------------------------------------------------------------
let made;
export function build({ problems, modules }) {
  const g = JSON.parse(read('lean/graph.json')), ctx = JSON.parse(read('lean/graph-context.json')), refs = JSON.parse(read('lean/explain/refs.json'));
  const th = themes(), prog = programme(), known = landmarks();
  const nodes = new Map(), byKey = new Map();
  const add = (n) => { if (nodes.has(n.id)) throw new Error(`graph: two nodes called ${n.id}`); nodes.set(n.id, Object.assign(n, { uses: [], defs: [], mathlib: [], usedBy: [], context: [], contextOf: [] })); return n; };
  const problemOf = Object.fromEntries(problems.filter((p) => modules[p.id]).map((p) => [modules[p.id], p]));

  // Which page shows a file of definitions: the first problem whose statement imports it.
  const defsOf = {};
  for (const p of Object.values(problemOf)) for (const [, d] of read(`lean/LeanBoard/Statements/${modules[p.id]}.lean`).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)) defsOf[d] ??= p;

  const files = new Map();
  const file = (path) => { // the declarations of a file, as the proof pages see them
    if (!files.has(path)) {
      const src = read(path);
      files.set(path, { src, lines: src.trimEnd().split('\n'), decls: declarations(src), sha: createHash('sha1').update(`blob ${Buffer.byteLength(src)}\0`).update(src).digest('hex') });
    }
    return files.get(path);
  };
  // The names of the proof pages, where two declarations of one name are told apart. The definitions of the statement come first and keep their name.
  const defFiles = (m) => [...read(`lean/LeanBoard/Statements/${m}.lean`).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((d) => `lean/LeanBoard/Defs/${d[1]}.lean`);
  for (const m of Object.keys(problemOf)) distinct([...defFiles(m), ...proofFiles(m)].map((f) => ({ id: f.split('/').pop().replace('.lean', ''), decls: file(f).decls })));
  const steps = {}; // declaration -> the step of the explanation that shows it
  for (const p of problems) {
    const path = `lean/explain/${p.id}.md`;
    if (existsSync(join(ROOT, path))) read(path).split(/^## /m).slice(1).forEach((s, i) => { for (const n of (s.match(/^lean: (.+)$/m)?.[1] ?? '').split(', ')) steps[`${p.id} ${n}`] ??= { n: i + 1, title: s.split('\n')[0] }; });
  }

  for (const d of g.declarations) {
    const [module, full] = d.key.split(':');
    const path = `lean/${module.replace(/\./g, '/')}.lean`;
    const [, part, top] = module.split('.');
    const p = part === 'Defs' ? defsOf[top] : problemOf[ownerOf(path)];
    if (!p) throw new Error(`lean/graph.json has ${d.key}, which belongs to no problem of lean/problems.json: run lua tools/graph/make.lua`);
    const f = file(path);
    const src = f.decls.filter((x) => full === (x.bare ?? x.name) || full.endsWith(`.${x.bare ?? x.name}`) || ((x.kind === 'notation' || x.nameless) && x.start < d.line && d.line <= x.end))
      .sort((a, b) => Math.abs(a.at - d.line) - Math.abs(b.at - d.line))[0];
    if (!src) throw new Error(`lean/graph.json has ${d.key}, but ${path} does not declare it: run lua tools/graph/make.lua`);
    const main = full === p.decl;
    const n = add({ id: main ? p.id : `${p.id}.${src.name}`, kind: main ? 'theorem' : d.kind === 'def' ? 'def' : 'lemma', name: src.name, full, title: main ? p.title : src.name, p, data: d, origin: 'here',
      href: `/p/${p.id}/#decl-${src.name}`, sha: f.sha, doc: src.doc, step: steps[`${p.id} ${src.name}`], mathlibAll: d.mathlibAll,
      lean: f.lines.slice(src.at, src.split ?? Math.min(src.end, src.at + 12)).join('\n') });
    byKey.set(d.key, n);
  }
  for (const p of Object.values(problemOf)) if (!nodes.has(p.id)) throw new Error(`lean/graph.json does not have ${p.decl}: run lua tools/graph/make.lua`);

  const label = {};
  for (const r of Object.values(refs)) if (r.decl) label[r.decl] ??= r.label;
  Object.assign(label, ctx.mathlib);
  const usedNames = new Set(g.declarations.filter((d) => byKey.get(d.key).kind !== 'def').flatMap((d) => d.mathlib));
  for (const t of g.theorems) if (usedNames.has(t.name)) add({ id: `mathlib.${t.name}`, kind: 'mathlib', name: t.name, title: label[t.name] ?? t.name, plain: !!label[t.name], origin: 'known', href: DOCS(t, g.mathlib), doc: t.doc, module: t.module });

  for (const [key, n] of byKey) {
    // A definition is not a step of a proof, so it is named but not drawn. A lemma used inside a definition counts for its users.
    const seen = new Set();
    const walk = (keys) => { for (const k of keys) {
      if (seen.has(k) || k === key) continue;
      seen.add(k);
      const m = byKey.get(k);
      if (m.kind === 'def') { n.defs.push(m); walk(m.data.uses); } else n.uses.push(m);
    } };
    walk(n.data.uses);
    n.mathlib = n.data.mathlib.map((t) => nodes.get(`mathlib.${t}`)).filter(Boolean);
    if (n.kind !== 'def') for (const m of [...n.uses, ...n.mathlib]) m.usedBy.push(n);
  }

  // The most telling first: those with a plain name, then those that few proofs use.
  for (const n of nodes.values()) n.mathlib.sort((a, b) => b.plain - a.plain || a.usedBy.length - b.usedBy.length);

  for (const c of ctx.nodes) add({ ...c, id: `context.${c.id}`, kind: 'context', origin: 'known', href: c.url, status: c.when });
  for (const e of ctx.edges) {
    const from = nodes.get(e.from);
    if (from?.kind !== 'theorem' || !ctx.kinds[e.how] || !e.why) throw new Error(`lean/graph-context.json: the edge from ${e.from} to ${e.to} needs a theorem of ours, a known "how" and a "why"`);
    const m = prog.problems.find((x) => x.id === e.to);
    if (m && !nodes.has(`context.${m.id}`)) add({ id: `context.${m.id}`, kind: 'context', origin: 'known', title: m.title, href: `/millennium/${m.id}/`, text: m.question, source: 'our page about it', status: 'Millennium problem', millennium: true });
    const k = known.problems.find((x) => x.id === e.to);
    if (k && !nodes.has(`context.${k.id}`)) add({ id: `context.${k.id}`, kind: 'context', origin: 'known', title: k.title, href: `/known/${k.id}/`, text: k.question, source: 'our page about it', status: 'Proved elsewhere' });
    const to = nodes.get(`context.${e.to}`) ?? nodes.get(e.to);
    if (!to || to === from) throw new Error(`lean/graph-context.json: no node called ${e.to}`);
    from.context.push({ node: to, how: ctx.kinds[e.how], why: e.why });
    to.contextOf.push({ node: from, how: ctx.kinds[e.how], why: e.why });
  }

  const theorems = [...nodes.values()].filter((n) => n.kind === 'theorem');
  for (const t of theorems) {
    // Everything beneath a theorem, down to the next page: a theorem or lemma of another page is shown and not opened.
    t.map = new Map([[t.id, t]]);
    const down = (n) => { for (const m of [...n.uses, ...n.mathlib]) if (!t.map.has(m.id)) { t.map.set(m.id, m); if (m.p === t.p && m.kind === 'lemma') down(m); } };
    down(t);
    t.lemmas = [...nodes.values()].filter((n) => n.kind === 'lemma' && n.p === t.p);
    t.spare = t.lemmas.filter((n) => !t.map.has(n.id));
    // The other theorems whose pages this proof draws on, with what it takes from each.
    t.rests = new Map();
    for (const n of t.map.values()) if (n.p && n.p !== t.p) { const o = nodes.get(n.p.id); t.rests.set(o, [...(t.rests.get(o) ?? []), n]); }
    t.total = g.mathlibTheorems[modules[t.id]];
  }
  const groups = th.groups.map((gr) => ({ ...gr, theorems: theorems.filter((t) => th.problems[t.id].group === gr.id) })).filter((x) => x.theorems.length);
  return { g, ctx, nodes, theorems, groups };
}
// The problems as the builder set them. The modules are not in that data, so they are read again.
function data() {
  const { problems } = get();
  if (made?.problems !== problems) made = { problems, ...build({ problems, modules: Object.fromEntries(JSON.parse(read('lean/problems.json')).problems.map((p) => [p.id, p.module])) }) };
  return made;
}

// ---- the layout: rows, with lines that run between the boxes ----------------------------------------------
const STRIPS = 4; // Mathlib theorems drawn below one box; the text beside the map names the others
const CH = { mono: 7.0, text: 6.9 }, LINE = 16;
function wrap(text, w, mono) {
  const max = Math.floor((w - (mono ? 8 : 14)) / (mono ? CH.mono : CH.text));
  const words = mono ? text.split(/(?<=_)|(?=\.)/) : text.split(/(?<= )/);
  const out = [''];
  for (let x of words) {
    while (x.trimEnd().length > max) { if (out.at(-1)) out.push(''); out[out.length - 1] = x.slice(0, max); x = x.slice(max); out.push(''); }
    if ((out.at(-1) + x).trimEnd().length > max && out.at(-1)) out.push('');
    out[out.length - 1] += x;
  }
  return out.map((s) => s.trimEnd()).filter(Boolean);
}

// items: [{ w, h, context }]; edges: [{ a, b, kind }] with a above b, as indices. cap: the boxes in a row.
// A line that skips a row passes through a gap kept for it. Lines of logic to one box share that gap, and so do lines of
// context from one box.
export function layout(items, edges, { cap, gap = 12, lane = 2, vgap = 38 }) {
  const N = items.length;
  const up = items.map(() => []), down = items.map(() => []);
  for (const e of edges) { up[e.b].push(e.a); down[e.a].push(e.b); }
  const height = Array(N).fill(-1);
  const tall = (i) => (height[i] >= 0 ? height[i] : (height[i] = 0, height[i] = Math.max(-1, ...down[i].map(tall)) + 1));
  items.forEach((_, i) => tall(i));
  // Rows from the top: a box waits until all boxes above it are placed. The longest chains go first.
  const row = Array(N).fill(-1), rows = [[]];
  const sky = (i) => items[i].context, solid = items.map((_, i) => i).filter((i) => !sky(i));
  while (solid.some((i) => row[i] < 0)) {
    const r = rows.length;
    const free = solid.filter((i) => row[i] < 0 && up[i].every((u) => sky(u) || (row[u] >= 0 && row[u] < r)));
    if (!free.length) throw new Error('graph: the lines go in a circle');
    free.sort((x, y) => height[y] - height[x] || x - y);
    rows.push(free.slice(0, cap).map((i) => ({ i, w: items[i].w })));
    for (const v of rows[r]) row[v.i] = r;
  }
  // Context stands right above the first box it belongs to: in the row there if it has room, else in a new row.
  const above = new Map();
  items.forEach((_, i) => { if (sky(i)) { const r = Math.min(...down[i].map((j) => row[j])) - 1; above.set(r, [...(above.get(r) ?? []), i]); } });
  for (const [r, list] of [...above].sort((x, y) => y[0] - x[0])) {
    if (rows[r].length + list.length <= cap) rows[r].push(...list.map((i) => ({ i, w: items[i].w })));
    else while (list.length) rows.splice(r + 1, 0, list.splice(0, cap).map((i) => ({ i, w: items[i].w })));
  }
  rows.forEach((l, r) => { for (const v of l) row[v.i] = r; });
  if (!rows[0].length) { rows.shift(); row.forEach((r, i) => { row[i] = r - 1; }); }
  // Lanes for the long lines.
  const laneAt = new Map(), laneOf = (e, r) => `${e.kind === 'context' ? `from ${e.a}` : `to ${e.b}`} ${r}`;
  for (const e of edges) for (let r = row[e.a] + 1; r < row[e.b]; r++) if (!laneAt.has(laneOf(e, r))) { const v = { w: lane }; laneAt.set(laneOf(e, r), v); rows[r].push(v); }
  const at = new Map(rows.flatMap((r) => r.filter((v) => v.i !== undefined).map((v) => [v.i, v])));
  const links = []; // between neighbouring rows
  const paths = edges.map((e) => {
    const p = [at.get(e.a)];
    for (let r = row[e.a] + 1; r < row[e.b]; r++) p.push(laneAt.get(laneOf(e, r)));
    p.push(at.get(e.b));
    for (let i = 1; i < p.length; i++) links.push([p[i - 1], p[i]]);
    return p;
  });
  for (const v of rows.flat()) { v.up = links.filter((l) => l[1] === v).map((l) => l[0]); v.down = links.filter((l) => l[0] === v).map((l) => l[1]); }
  // Order inside the rows: each box goes to the middle of its neighbours, a few times, and the best order is kept.
  const place = () => rows.forEach((r) => { const w = r.reduce((s, v) => s + v.w + gap, -gap); let x = -w / 2; for (const v of r) { v.x = x + v.w / 2; x += v.w + gap; } });
  const crossings = () => { let c = 0; for (let r = 1; r < rows.length; r++) { const L = [...new Set(rows[r].flatMap((v) => v.up.map((u) => [u.x, v.x])))]; for (let i = 0; i < L.length; i++) for (let j = 0; j < i; j++) if ((L[i][0] - L[j][0]) * (L[i][1] - L[j][1]) < 0) c++; } return c; };
  place();
  let best = rows.map((r) => [...r]), least = crossings();
  const mean = (l, or) => (l.length ? l.reduce((s, v) => s + v.x, 0) / l.length : or);
  for (let k = 0; k < 24; k++) {
    for (const r of k % 2 ? [...rows].reverse() : rows) { const want = new Map(r.map((v) => [v, mean(k % 2 ? v.down : v.up, v.x)])); r.sort((a, b) => want.get(a) - want.get(b)); place(); }
    const c = crossings();
    if (c < least) { least = c; best = rows.map((r) => [...r]); }
  }
  best.forEach((r, i) => { rows[i].splice(0, rows[i].length, ...r); });
  place();
  // Then the places: near the neighbours, in order, without overlap (least squares by pooling).
  const W = Math.max(...rows.map((r) => r.reduce((s, v) => s + v.w + gap, -gap)));
  for (let k = 0; k < 30; k++) for (const r of k % 2 ? [...rows].reverse() : rows) {
    let off = 0;
    const offs = r.map((v, i) => { if (i) off += (r[i - 1].w + v.w) / 2 + gap; return off; });
    const blocks = [];
    r.forEach((v, i) => {
      let b = { s: mean([...v.up, ...v.down], v.x) - offs[i], n: 1, k: 1 };
      while (blocks.length && blocks.at(-1).s / blocks.at(-1).n > b.s / b.n) { const a = blocks.pop(); b = { s: a.s + b.s, n: a.n + b.n, k: a.k + b.k }; }
      blocks.push(b);
    });
    const lo = -W / 2 + r[0].w / 2, hi = W / 2 - r.at(-1).w / 2 - off;
    let i = 0;
    for (const b of blocks) for (let j = 0; j < b.k; j++, i++) r[i].x = Math.min(hi, Math.max(lo, b.s / b.n)) + offs[i];
  }
  let y = 2;
  for (const r of rows) {
    const h = Math.max(...r.map((v) => (v.i === undefined ? 0 : items[v.i].h)));
    for (const v of r) { v.y = y; v.h = v.i === undefined ? h : items[v.i].h; v.x += W / 2 + 1; }
    y += h + vgap;
  }
  const f = (x) => Math.round(x * 10) / 10;
  return { W: Math.ceil(W + 2), H: Math.ceil(y - vgap + 2), crossings: least,
    boxes: items.map((_, i) => { const v = at.get(i); return { x: f(v.x - v.w / 2), y: f(v.y), w: v.w, h: v.h }; }),
    paths: paths.map((p) => {
      let d = `M${f(p[0].x)} ${f(p[0].y + p[0].h)}`, from = p[0].y + p[0].h;
      for (let i = 1; i < p.length; i++) {
        const [a, b] = [p[i - 1], p[i]], m = f((from + b.y) / 2);
        d += `C${f(a.x)} ${m} ${f(b.x)} ${m} ${f(b.x)} ${f(b.y)}`;
        if (i < p.length - 1) d += `V${f(from = b.y + b.h)}`;
      }
      return { d, x: f(p.at(-1).x), y: f(p.at(-1).y) };
    }) };
}

// ---- the drawing --------------------------------------------------------------------------------------------
// Leaves out a line of logic when a longer way of logic through the drawing says the same.
export function reduce(edges, n) {
  const out = Array.from({ length: n }, () => new Set());
  for (const e of edges) if (e.kind === 'logic') out[e.a].add(e.b);
  const reach = Array(n);
  const all = (i) => (reach[i] ??= new Set([...out[i]].flatMap((j) => [j, ...all(j)])));
  return edges.filter((e) => e.kind !== 'logic' || ![...out[e.a]].some((j) => j !== e.b && all(j).has(e.b)));
}

// Boxes that hang together are laid out together; the groups then stand side by side, as many as fit the width.
function arrange(items, edges, { cap, width, vgap }) {
  const part = items.map((_, i) => i), root = (i) => (part[i] === i ? i : root(part[i]));
  for (const e of edges) part[root(e.a)] = root(e.b);
  const parts = [...new Set(items.map((_, i) => root(i)))].map((r) => {
    const own = items.map((_, i) => i).filter((i) => root(i) === r), at = new Map(own.map((i, j) => [i, j])), lines = edges.filter((e) => at.has(e.a));
    return { own, lines, L: layout(own.map((i) => items[i]), lines.map((e) => ({ ...e, a: at.get(e.a), b: at.get(e.b) })), { cap, vgap }) };
  }).sort((a, b) => b.own.length - a.own.length);
  const shelves = [], gap = 22;
  for (const p of parts) {
    const s = shelves.find((x) => x.w + gap + p.L.W <= width);
    if (s) { p.x = s.w + gap; s.w += gap + p.L.W; s.h = Math.max(s.h, p.L.H); s.parts.push(p); } else { p.x = 0; shelves.push({ w: p.L.W, h: p.L.H, parts: [p] }); }
  }
  const W = Math.max(...shelves.map((s) => s.w));
  let y = 0;
  for (const s of shelves) {
    for (const p of s.parts) {
      const x = p.x + Math.round((W - s.w) / 2);
      Object.assign(p, { left: x, top: y });
    }
    y += s.h + 34;
  }
  return { W, H: y - 34, parts };
}

const code = (n) => (n.kind === 'mathlib' && !n.plain) || n.kind === 'lemma';
// `strips`: the Mathlib theorems of each box, drawn as a strip below it. They need no lines.
// `caps`: the numbers of boxes in a row to try. The lowest drawing that fits `fit` wins, or else the one that needs least scrolling.
function draw(list, edges, { caps, fit, ...rest }) {
  const all = caps.map((cap) => drawAt(list, edges, { cap, ...rest })), ok = all.filter((d) => d.W <= fit);
  return (ok.length ? ok.sort((a, b) => a.H - b.H) : all.sort((a, b) => a.W + a.H / 4 - b.W - b.H / 4))[0].svg;
}
function drawAt(list, edges, { cap, sub = {}, strips = () => [], boxW, label, link = (n) => `#${n.id}`, width = 0, home, vgap = 38 }) {
  const tall = (lines, more) => lines.length * LINE + more;
  const items = list.map((n) => {
    const w = boxW(n), lines = wrap(n.title, w, code(n)), all = strips(n), few = all.length > STRIPS + 1 ? all.slice(0, STRIPS) : all;
    const low = few.map((m) => { const l = wrap(m.title, w - 12, code(m)); return { m, lines: l, h: tall(l, 9) }; });
    if (few.length < all.length) low.push({ lines: [`and ${all.length - few.length} more`], h: tall([0], 9) });
    const body = tall(lines, 12) + (sub[n.id] ? LINE : 0);
    return { n, w, lines, body, low, context: n.kind === 'context', h: body + low.reduce((s, x) => s + x.h, 0) };
  });
  const at = new Map(list.map((n, i) => [n.id, i]));
  const E = reduce(edges.map((e) => ({ ...e, a: at.get(e.from.id), b: at.get(e.to.id) })), list.length);
  const A = arrange(items, E, { cap, width, vgap });
  const words = (lines, x, y, n, more = '') => `<text x="${x}" y="${y}"${code(n) ? ' class="m"' : ''}>${lines.map((l, j) => `<tspan x="${x}"${j ? ` dy="${LINE}"` : ''}>${esc(l)}</tspan>`).join('')}${more ? `<tspan class="sub" x="${x}" dy="${LINE}">${esc(more)}</tspan>` : ''}</text>`;
  const groups = A.parts.map(({ own, lines, L, left, top }) => {
    const drawn = lines.map((e, i) => {
      const p = L.paths[i];
      return `<g class="e ${e.kind}" data-a="${esc(e.from.id)}" data-b="${esc(e.to.id)}"><path d="${p.d}"/>${e.kind === 'logic' ? `<path class="ah" d="M${p.x} ${p.y}l-4 -7h8z"/>` : ''}</g>`;
    });
    const boxes = own.map((i, j) => {
      const it = items[i], b = L.boxes[j], n = it.n, mid = b.x + b.w / 2;
      let y = b.y + it.body;
      const low = it.low.map(({ m, lines: l, h }) => { const o = `<rect x="${b.x + 6}" y="${y}" width="${b.w - 12}" height="${h}"/>${words(l, mid, y + 16, m ?? {})}`; y += h; return m ? `<a href="${esc(link(m))}" class="n mathlib" data-n="${esc(m.id)}">${o}</a>` : `<g class="more">${o}</g>`; }).join('');
      return `<a href="${esc(link(n))}" class="n ${n.kind}${home && n.p && n.p !== home ? ' away' : ''}" data-n="${esc(n.id)}"><rect x="${b.x}" y="${b.y}" width="${b.w}" height="${it.body}" rx="${n.kind === 'context' ? 14 : 6}"/>${words(it.lines, mid, b.y + 19, n, sub[n.id])}</a>${low}`;
    });
    return `<g${left || top ? ` transform="translate(${left} ${top})"` : ''}>${[...drawn, ...boxes].join('\n')}</g>`;
  });
  const svg = `<svg class="gsvg" viewBox="0 0 ${A.W} ${A.H}" width="${A.W}" height="${A.H}" role="group" aria-label="${esc(label)}">\n${groups.join('\n')}</svg>`;
  return { svg, W: A.W, H: A.H };
}
const two = (f) => `<div class="gscroll wide">${f(true)}</div><div class="gscroll narrow">${f(false)}</div>`; // one drawing for a desktop, one for a phone

// A map with hundreds of boxes shows nothing. When a proof rests on more than MANY lemmas, only those that a step of an
// explanation names are drawn. A line then means: uses it, directly or through lemmas that are not drawn. A lemma of another
// page is not opened here, so no line passes through it.
const MANY = 60;
export function drawn(t) {
  const all = [...t.map.values()].filter((n) => n.kind !== 'mathlib'), lemma = (n) => n !== t && n.kind === 'lemma';
  const many = all.filter(lemma).length > MANY, hidden = (n) => many && lemma(n) && !n.step;
  const uses = (n) => {
    const out = new Set(), seen = new Set();
    const walk = (m) => { for (const u of m.uses) if (!hidden(u)) out.add(u); else if (u.p === t.p && !seen.has(u)) { seen.add(u); walk(u); } };
    walk(n);
    return [...out];
  };
  return { boxes: all.filter((n) => !hidden(n)), uses, left: all.filter(hidden).length };
}
const leftOut = (t) => { const { left } = drawn(t); return left ? ` The map draws only the lemmas that an explanation names. A line can pass through some of the other ${left}.` : ''; };

function mapOf(t, { mathlib = true, link, wide } = {}) {
  const { boxes: inside, uses } = drawn(t), open = (n) => n === t || (n.p === t.p && n.kind === 'lemma');
  const edges = [...t.context.map((c) => ({ from: c.node, to: t, kind: 'context' })),
    ...inside.filter(open).flatMap((n) => uses(n).map((m) => ({ from: n, to: m, kind: 'logic' })))];
  const sub = {};
  for (const n of inside) if (n.p !== t.p) sub[n.id] = n.kind === 'lemma' ? `from ${short(n.p.title, 17)}` : 'has its own map';
  for (const c of t.context) sub[c.node.id] = c.node.status ?? 'Formalised here';
  return draw([...t.context.map((c) => c.node), ...inside], edges, { ...(wide ? { caps: [3, 4, 5], fit: 850 } : { caps: [1, 2], fit: 358 }), boxW: (n) => (n === t ? 230 : wide ? 158 : 152), sub, home: t.p, link, vgap: mathlib ? 38 : 28,
    strips: (n) => (mathlib && open(n) ? n.mathlib : []), label: `${t.title}: what it belongs to, above, and what its proof rests on, below` });
}
const short = (s, n) => (s.length <= n ? s : `${s.slice(0, n - 1).trimEnd()}…`);

// For a problem page: the lemmas of its proof and the results around it, as static HTML. The page needs /graph.css.
// Links go to the declarations on that page, so the page must show them (it does, if it uses ProofPage).
export function localGraph(problem) {
  const id = problem.id ?? problem;
  const t = data().nodes.get(id);
  if (!t) return '';
  const link = (n) => (n.kind === 'context' ? `/graph/#${n.id}` : n.p === t.p ? `#decl-${n.name}` : n.kind === 'theorem' ? `/p/${n.p.id}/` : n.href);
  const own = [...t.map.values()].filter((n) => n.kind === 'lemma' && n.p === t.p).length, named = [...t.map.values()].filter((n) => n.kind === 'mathlib').length;
  return `<div class="glocal">${two((wide) => mapOf(t, { mathlib: false, link, wide }))}
<ul class="small gkey">
<li><span class="key logic" aria-hidden="true"></span><strong>Solid line: logic.</strong> The proof above uses the lemma or theorem below, as Lean records it (${plural(own, 'lemma')}).${leftOut(t)}</li>${t.context.length ? `
<li><span class="key context" aria-hidden="true"></span><strong>Dotted line: context.</strong> The two belong together. This is no proof of anything.</li>` : ''}
</ul>
<p class="small"><a href="/graph/#${esc(id)}">Walk through the whole graph</a>${named ? `, with ${plural(named, 'theorem')} from Mathlib` : ''}.</p></div>`;
}

// ---- the words ----------------------------------------------------------------------------------------------
// A docstring, with its code and mathematics. Mathlib writes escaped brackets and bold names.
function prose(s) {
  return s.replace(/\\([()[\]])/g, '$1').split(/(`[^`]+`|\$[^$]+\$|\[[^\]]+\]\(https?:[^)\s]+\)|\*\*[^*]+\*\*|\*[^* ][^*]*\*)/).map((x) => {
    if (/^`.+`$/.test(x)) return `<code>${esc(x.slice(1, -1))}</code>`;
    if (/^\$.+\$$/.test(x)) { try { return math(x.slice(1, -1)); } catch { return `<code>${esc(x.slice(1, -1))}</code>`; } }
    if (/^\*\*/.test(x)) return `<strong>${esc(x.slice(2, -2))}</strong>`;
    if (/^\*[^*]/.test(x)) return `<em>${esc(x.slice(1, -1))}</em>`;
    const l = x.match(/^\[([^\]]+)\]\((.+)\)$/);
    return esc(l ? l[1] : x);
  }).join('');
}
const face = (n) => (code(n) || n.kind === 'def' ? `<code>${esc(n.title)}</code>` : esc(n.title));
const to = (n, t) => (n.kind === 'def' ? `<a href="${esc(n.href)}">${face(n)}</a>` : `<a href="#${esc(n.id)}">${face(n)}</a>`) + (t && n.p && n.p !== t.p && n.kind === 'lemma' ? ` <span class="small">(${esc(n.p.title)})</span>` : '');
const row = (head, list) => (list.length ? `<h4>${head}</h4><ul>${list.map((x) => `<li>${x}</li>`).join('')}</ul>` : '');

function article(n) {
  const kind = { theorem: 'Theorem', lemma: `Lemma for “${esc(n.p?.title)}”`, mathlib: 'Theorem in Mathlib, Lean’s mathematics library', context: 'Context' }[n.kind];
  let said, state = '', links, lean = '';
  if (n.kind === 'theorem' || n.kind === 'lemma') {
    const s = status(n.p);
    state = n.kind === 'theorem' ? `<span class="chip s-${s.id}">${esc(s.label)}</span>` : s.id === 'checked' ? '<span class="chip s-checked">Checked with its theorem</span>' : `<span class="chip s-${s.id}">${esc(s.label)}</span>`;
    said = n.kind === 'theorem' ? `<p>${esc(n.p.plain)}</p>` : n.doc ? `<p>${prose(n.doc)}</p>` : '<p class="small">This lemma has no description in words. The Lean statement is below.</p>';
    links = [`<a href="${esc(n.href)}">Proof in Lean</a>`, ...(n.kind === 'theorem' ? [`<a href="/p/${n.p.id}/">Page of this theorem</a>`] : n.step ? [`<a href="/p/${n.p.id}/#proof-${n.step.n}">Explained in step ${n.step.n}</a>`] : []), `<a href="/blob/${n.sha}.txt">Lean source</a>`];
    lean = `<details><summary>Statement in Lean</summary><pre class="plain stmt"><code>${esc(n.lean)}</code></pre></details>`;
  } else if (n.kind === 'mathlib') {
    said = `${n.plain ? `<p><code>${esc(n.name)}</code></p>` : ''}${n.doc ? `<p>${prose(n.doc)}</p>` : '<p class="small">Mathlib has no description of it in words.</p>'}`;
    links = [`<a href="${esc(n.href)}">Statement and proof in Mathlib</a>`];
  } else {
    said = `<p>${esc(n.text)}</p>`;
    state = n.status ? `<span class="small">${esc(n.status)}</span>` : '';
    links = [`<a href="${esc(n.href)}">${n.millennium ? 'What is known about it, and what is not' : `Read about it: ${esc(n.source)}`}</a>`];
  }
  const rest = n.mathlibAll - n.mathlib.length;
  const users = [...n.usedBy].sort((a, b) => (a.kind === 'theorem' ? 0 : 1) - (b.kind === 'theorem' ? 0 : 1));
  return `<article class="gnode" id="${esc(n.id)}" data-kind="${n.kind}"><p class="small">${kind}</p>
<h3 tabindex="-1">${face(n)}</h3><p>${origin(n.origin)} ${state}</p>
${said}${lean}<p class="glinks">${links.join(' ')}</p>
${row('Its proof uses', n.uses.map((m) => to(m, n)))}${n.data ? row('And from Mathlib', [...n.mathlib.map((m) => to(m)), ...(rest > 0 ? [`<span class="small">${n.mathlib.length ? `${rest} more, not named here` : `${plural(rest, 'theorem')}, none of them named here`}</span>`] : [])]) : ''}${row('Definitions it uses', n.defs.map((m) => to(m)))}
${row('Used by', users.map((m) => to(m, n)))}
${row('Context, not proof', [...n.context, ...n.contextOf.map((c) => ({ ...c, back: true }))].map((c) => `${c.back ? `${to(c.node)}: ${esc(c.how.toLowerCase())} this.` : `${esc(c.how)} ${to(c.node)}.`} ${esc(c.why)}`))}
</article>`;
}

function tree(t) {
  const seen = new Set();
  const item = (n) => {
    const again = seen.has(n.id), open = n === t || (n.p === t.p && n.kind === 'lemma');
    seen.add(n.id);
    const kids = [...n.uses, ...n.mathlib];
    return `<li>${to(n, t)}${again && open && kids.length ? ' <span class="small">(see above)</span>' : ''}${!again && open && kids.length ? `<ul>${kids.map(item).join('')}</ul>` : ''}</li>`;
  };
  return `<details class="gtree"><summary>The same as a list</summary><ul>${item(t)}</ul></details>`;
}

function overview(g) {
  const inside = new Set(g.theorems), list = new Set(), edges = [];
  for (const t of g.theorems) for (const c of t.context) { list.add(c.node); edges.push({ from: c.node, to: t, kind: 'context' }); }
  for (const t of g.theorems) list.add(t);
  for (const t of g.theorems) for (const o of t.rests.keys()) { list.add(o); edges.push({ from: t, to: o, kind: 'logic' }); }
  const sub = {};
  for (const n of list) {
    if (n.kind === 'context') sub[n.id] = n.status;
    else sub[n.id] = !inside.has(n) ? `under “${short(data().groups.find((x) => x.theorems.includes(n)).title, 18)}”` : status(n.p).id !== 'checked' ? status(n.p).label : n.lemmas.length ? plural(n.lemmas.length, 'lemma') : 'proved in one piece';
  }
  return `<section class="gover" aria-labelledby="g-${esc(g.id)}"><h3 id="g-${esc(g.id)}">${esc(g.title)}</h3>
${two((wide) => draw([...list], edges, { ...(wide ? { caps: [4, 5], fit: 1020 } : { caps: [2], fit: 358 }), boxW: () => (wide ? 176 : 155), sub, width: wide ? 1020 : 354, label: `${g.title}: theorems and what they belong to` }))}</section>`;
}

const LEGEND = `<ul class="glegend">
<li><svg viewBox="0 0 34 22" aria-hidden="true"><rect class="here" x="2" y="3" width="30" height="16" rx="5"/></svg>${origin('here')} our theorem or lemma: known mathematics, with a Lean proof written here</li>
<li><svg viewBox="0 0 34 22" aria-hidden="true"><rect class="lib" x="2" y="3" width="30" height="16"/></svg>${origin('known')} a theorem of Mathlib, Lean’s mathematics library. It hangs below the box whose proof uses it.</li>
<li><svg viewBox="0 0 34 22" aria-hidden="true"><rect class="ctx" x="2" y="3" width="30" height="16" rx="8"/></svg>${origin('known')} context: a famous problem or an older result. It is not proved here.</li>
<li><svg viewBox="0 0 34 22" aria-hidden="true"><path class="lo" d="M17 0V14"/><path class="ah" d="M17 21l-4 -7h8z"/></svg><strong>Solid line: logic.</strong> The proof above uses the theorem below. Lean recorded this.</li>
<li><svg viewBox="0 0 34 22" aria-hidden="true"><path class="co" d="M17 0V22"/></svg><strong>Dotted line: context.</strong> The two belong together. This is no proof of anything. We wrote these lines by hand.</li>
</ul>`;

export function graphPage(shell) {
  const { g, ctx, nodes, theorems, groups } = data();
  const all = [...nodes.values()], lib = all.filter((n) => n.kind === 'mathlib'), around = all.filter((n) => n.kind === 'context');
  const lemmas = all.filter((n) => n.kind === 'lemma').length;
  const checked = theorems.filter((t) => status(t.p).id === 'checked').length;
  const borrow = theorems.flatMap((t) => [...t.rests].filter(([o, l]) => !l.includes(o)).map(([o, l]) => [t, o, l]));
  return shell({ title: 'What rests on what · Lean progress board', current: '/graph/', assets: ['/graph.css', '/graph.js'],
    description: `A map of ${theorems.length} known theorems with Lean proofs written here: which lemmas and which Mathlib theorems each proof uses, and which famous problems they belong to.`,
    body: `
<main id="main" class="wide graph">
${picture('graph', '(min-width:60rem) 40rem, 100vw') ? `<figure class="scene gpic">${picture('graph', '(min-width:60rem) 40rem, 100vw')}${pictures().graph.caption ? `<figcaption>${esc(pictures().graph.caption)}</figcaption>` : ''}</figure>` : ''}
<h1>What rests on what</h1>
<p class="lead">${checked === theorems.length ? `${theorems.length} theorems have` : `${checked} of ${theorems.length} theorems have`} a Lean proof here that the Lean kernel checked, with ${lemmas} lemmas. Choose one to see what its proof stands on.</p>
<p class="note">All of them are known mathematics, and no person has reviewed the Lean statements yet. The Riemann hypothesis and the Navier–Stokes problem appear only as context. Nothing here proves them, or part of them.</p>
<div id="overview"><h2 tabindex="-1">The theorems, by subject</h2>
${LEGEND}
${borrow.length ? `<p class="small">Between two theorems, a solid line can also mean that one proof borrows lemmas from the page of the other, and not the theorem itself. So it is here: ${borrow.map(([t, o, l]) => `${to(t)} borrows ${l.map((n) => to(n)).join(', ')} from “${esc(o.title)}”`).join('; ')}.</p>` : ''}
${groups.map(overview).join('\n')}</div>
<div id="walk"><h2 class="nojs">Theorem by theorem</h2>
<nav class="gbar" aria-label="Graph" hidden><a href="#overview">← All theorems</a><p class="small">Arrow keys move between the boxes, Enter opens one.</p></nav>
<div class="gcols"><div class="gmaps">
${theorems.map((t) => { const own = t.lemmas.length - t.spare.length, named = [...t.map.values()].filter((n) => n.kind === 'mathlib').length; return `<section class="gmap" data-map="${esc(t.id)}" aria-label="${esc(t.title)}"><h3>${esc(t.title)}</h3>
<p class="small">${own ? `${plural(own, 'lemma')} of its own. ` : 'Proved in one piece. '}Its files use ${plural(t.total, 'Mathlib theorem')}${named ? `; ${named} of them ${named === 1 ? 'is' : 'are'} named here` : '; none of them is named here'}. <a href="#rule">Which ones, and why</a>${leftOut(t)}</p>
${two((wide) => mapOf(t, { wide }))}
${tree(t)}${t.spare.length ? `<p class="small">Also proved in these files, and not used by the theorem: ${t.spare.map((n) => to(n)).join(', ')}.</p>` : ''}</section>`; }).join('\n')}
</div>
<aside class="gpanel" aria-label="The chosen box" hidden></aside></div></div>
<div class="gall"><h2>Every theorem and lemma</h2>
${theorems.map((t) => [t, ...t.lemmas].map(article).join('\n')).join('\n')}
<h2>From Mathlib</h2>
${lib.map(article).join('\n')}
<h2>Context</h2>
${around.map(article).join('\n')}</div>
<section class="gdata"><h2>Where this comes from</h2>
<p><strong>Logic.</strong> On ${day(g.madeAt)} a small Lean program read the finished proofs and listed what each one uses. It read them with Lean ${esc(g.lean.slice(1))} and Mathlib ${esc(g.mathlib.slice(1))}, at commit <code>${esc(g.commit.slice(0, 7))}</code>. A line is left out when a longer way down says the same; the text beside the map lists every use. Definitions are named there, and not drawn.</p>
<p id="rule"><strong>Which Mathlib theorems are named.</strong> ${esc(g.rule)} The names in plain words are ours.</p>
<p><strong>Context.</strong> ${esc(ctx.written)}</p>
<p class="small">The data: <a href="https://github.com/8007342/lean/blob/main/lean/graph.json">lean/graph.json</a> and <a href="https://github.com/8007342/lean/blob/main/lean/graph-context.json">lean/graph-context.json</a>. To make the first again: <code>lua tools/graph/make.lua</code>.</p></section>
</main><footer class="wide"><p>Part of the <a href="/">Lean progress board</a>. <a href="https://github.com/8007342/lean">Source and history</a>.</p></footer>` });
}
