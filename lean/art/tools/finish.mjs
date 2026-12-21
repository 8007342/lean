// Turns a studio render into a candidate: crops the flawed edge, keeps 16:10, adds an exact overlay if one is given,
// and writes 1600 x 1000 WebP below 250 KB. The recipe of every candidate is in candidates.json beside the pictures.
//   node lean/art/tools/finish.mjs <folder with the renders>      renders are named <sha256, first 12>.png or by "render"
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

const list = JSON.parse(readFileSync(join(ART, 'candidates.json'), 'utf8'));
for (const c of list) {
  const source = readFileSync(join(from, `${c.render}.png`));
  const sha = createHash('sha256').update(source).digest('hex').slice(0, 12);
  if (sha !== c.sha256) throw new Error(`${c.render}: sha256 is ${sha}, the recipe says ${c.sha256}`);
  let img = sharp(source);
  const { width: W, height: H } = await img.metadata();
  if (c.drops) img = sharp(await img.composite([{ input: Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}">${drops(c.drops)}</svg>`) }]).png().toBuffer());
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
