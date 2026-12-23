// Turns a studio render into a candidate: crops the flawed edge, keeps 16:10, adds an exact overlay if one is given,
// and writes 1600 x 1000 WebP below 250 KB. The recipe of every candidate is in candidates.json beside the pictures.
//   node lean/art/tools/finish.mjs <folder with the renders> [problem ...]      only these problems, or all; renders are named <sha256, first 12>.png or by "render"
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import sharp from 'sharp';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..');
const from = globalThis.process.argv[2];

// Drops of light above the crates. Each is `ratio` times the one before, so "drops only shrink" is exact.
export function drops({ at, first, ratio }) {
  const one = ([x, y], i) => {
    const h = first * ratio ** i, w = h * 0.62, glow = h * 0.9, line = Math.max(1, h * 0.05);
    return `<circle cx="${x}" cy="${y - h * 0.42}" r="${glow}" fill="url(#g)"/>
<path d="M${x} ${y - h}C${x + w * 0.18} ${y - h * 0.7} ${x + w / 2} ${y - h * 0.52} ${x + w / 2} ${y - h * 0.3}A${w / 2} ${h * 0.3} 0 0 1 ${x - w / 2} ${y - h * 0.3}C${x - w / 2} ${y - h * 0.52} ${x - w * 0.18} ${y - h * 0.7} ${x} ${y - h}Z" fill="#ffd94a" stroke="#b7791f" stroke-width="${line}"/>
<ellipse cx="${x - w * 0.14}" cy="${y - h * 0.34}" rx="${w * 0.12}" ry="${h * 0.12}" fill="#fff6c9"/>`;
  };
  return `<defs><radialGradient id="g"><stop offset="0" stop-color="#ffe27a" stop-opacity=".75"/><stop offset="1" stop-color="#ffe27a" stop-opacity="0"/></radialGradient></defs>${at.map(one).join('')}`;
}

// A row of open crates, each `ratio` times the one before, on the floor line y. The frame is 5 % of the width, so with ratio
// 1.5 the opening (0.9 of the width) takes the whole crate before it. The last ones may run out of the picture, into the light.
export function crates({ x, y, first, ratio, n, light }, W, H) {
  let out = '', at = [], w = first;
  for (let i = 0; i < n; i++, w *= ratio) {
    const d = w * 0.2, u = w * 0.12, t = w * 0.05, line = Math.max(1.6, Math.min(4, w * 0.018)), top = y - w;
    const plank = (k) => `M${x + w} ${top + w * k}L${x + w + d} ${top + w * k - u}`;
    const grain = [0.22, 0.45, 0.7, 0.88].map((k) => `M${x + w * 0.2} ${top + t * 0.5}m${w * k * 0.6} 0h${w * 0.09}M${x + w * k * 0.8} ${y - t * 0.45}h${w * 0.1}`).join('');
    out += `<path d="M${x - w * 0.1} ${y + w * 0.015}L${x + w * 1.25} ${y + w * 0.015}L${x + w * 1.05} ${y + w * 0.1}L${x - w * 0.22} ${y + w * 0.1}Z" fill="#5b2a12" opacity=".33"/>
<g stroke="#2a1509" stroke-width="${line}" stroke-linejoin="round"><path d="M${x} ${top}l${d} ${-u}h${w}l${-d} ${u}Z" fill="#c98a4d"/><path d="M${x + w} ${top}l${d} ${-u}v${w}l${-d} ${u}Z" fill="#8a5427"/><path d="M${x} ${top}h${w}v${w}h${-w}Z" fill="#b37338"/>
<path d="M${x + t} ${top + t}h${w - 2 * t}v${w - 2 * t}h${2 * t - w}Z" fill="#5a3015"/></g>
<path d="M${x + t} ${top + t}l${w * 0.13} ${w * 0.08}v${w * 0.7}l${-w * 0.13} ${w * 0.12}Z" fill="#462410"/><path d="M${x + t} ${y - t}l${w * 0.13} ${-w * 0.12}h${w * 0.77 - t}v${w * 0.12}Z" fill="#7b4720"/>
<path d="${plank(0.33)}${plank(0.66)}${grain}" stroke="#4b2711" stroke-width="${line * 0.55}" fill="none"/>`;
    at.push([x + w * 0.6, top - u - 12 - i * 2]);
    x += w * 1.2 + 16;
  }
  // Light from the right falls over the last crates.
  out += `<defs><linearGradient id="l"><stop offset="0" stop-color="#fffdf2" stop-opacity="0"/><stop offset="1" stop-color="#fffdf2" stop-opacity=".9"/></linearGradient></defs><rect x="${light}" y="0" width="${W - light}" height="${H}" fill="url(#l)"/>`;
  return { svg: out, at };
}

// Mācron's antenna: a stem and one orb.
export function antenna({ x, y, h, r }) {
  return `<defs><radialGradient id="o"><stop offset="0" stop-color="#7ff3f6" stop-opacity=".8"/><stop offset="1" stop-color="#7ff3f6" stop-opacity="0"/></radialGradient></defs>
<circle cx="${x}" cy="${y - h}" r="${r * 2.3}" fill="url(#o)"/><path d="M${x} ${y}V${y - h}" stroke="#2a1b12" stroke-width="${r * 0.62}"/><path d="M${x} ${y}V${y - h}" stroke="#a9a48f" stroke-width="${r * 0.3}"/>
<circle cx="${x}" cy="${y - h}" r="${r}" fill="#4fdfe6" stroke="#2a1b12" stroke-width="${r * 0.2}"/><ellipse cx="${x - r * 0.3}" cy="${y - h - r * 0.35}" rx="${r * 0.28}" ry="${r * 0.2}" fill="#e9ffff"/>`;
}

// The seeds in the jars of mertens-third: the image model kept the order of the levels, not their sizes. Moves each heap down
// by `down` pixels inside its glass, so that its height is `first` times the product of (1 - 1/p), relative to the first jar.
export async function levels(source, { x, half, tops, base, down }) {
  const parts = [];
  for (const [i, cx] of x.entries()) {
    const d = down[i], left = cx - half, width = 2 * half, top = tops[i] - 5;
    if (!d) continue;
    parts.push({ input: await sharp(source).extract({ left, top: top - 6, width, height: 6 }).resize(width, d + 6, { fit: 'fill' }).png().toBuffer(), left, top: top - 6 });
    parts.push({ input: await sharp(source).extract({ left, top, width, height: base - d - top }).png().toBuffer(), left, top: top + d });
  }
  return sharp(source).composite(parts).png().toBuffer();
}

const svg = (W, H, body) => Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}">${body}</svg>`);

const list = JSON.parse(readFileSync(join(ART, 'candidates.json'), 'utf8'));
// node lean/art/tools/finish.mjs <folder> stage: draws the crates on the empty stage, as the layout for the last pass.
if (globalThis.process.argv[3] === 'stage') {
  const c = list.find((x) => x.crates);
  const { width: W, height: H } = await sharp(join(from, 'stage-3.png')).metadata();
  await sharp(join(from, 'stage-3.png')).composite([{ input: svg(W, H, crates(c.crates, W, H).svg) }]).png().toFile(join(from, 'stage-crates.png'));
  globalThis.process.exit();
}
const only = globalThis.process.argv.slice(3);
for (const c of list.filter((x) => !only.length || only.includes(x.problem))) {
  const source = readFileSync(join(from, `${c.render}.png`));
  const sha = createHash('sha256').update(source).digest('hex').slice(0, 12);
  if (sha !== c.sha256) throw new Error(`${c.render}: sha256 is ${sha}, the recipe says ${c.sha256}`);
  let img = sharp(c.levels ? await levels(source, c.levels) : source);
  const { width: W, height: H } = await img.metadata();
  // Exact overlays. The crates are only measured here; `stage` below draws them for the last pass of the image model.
  let over = '';
  if (c.drops) over += drops({ ...c.drops, at: c.drops.at ?? crates(c.crates, W, H).at });
  if (c.antenna) over += antenna(c.antenna);
  if (over) img = sharp(await img.composite([{ input: svg(W, H, over) }]).png().toBuffer());
  // The widest 16:10 box inside what is left after cropping `cut` = [top, right, bottom, left] (parts of the whole).
  const [t, r, b, l] = c.cut ?? [0, 0, 0, 0];
  const w0 = W * (1 - l - r), h0 = H * (1 - t - b), w = Math.floor(Math.min(w0, h0 * 1.6)), h = Math.floor(w / 1.6);
  const left = Math.round(W * l + (w0 - w) * (c.x ?? 0.5)), top = Math.round(H * t + (h0 - h) / 2);
  const box = await img.extract({ left, top, width: w, height: h }).resize(1600, 1000).png().toBuffer();
  const file = join(ART, c.problem, `candidate-${c.n}.webp`);
  mkdirSync(dirname(file), { recursive: true });
  let quality = 90, out;
  do { out = await sharp(box).webp({ quality, effort: 6 }).toBuffer(); quality -= 6; } while (out.length > 250000);
  writeFileSync(file, out);
  console.log(`${c.problem}/candidate-${c.n}.webp ${Math.round(out.length / 1000)} KB, quality ${quality + 6}`);
}
