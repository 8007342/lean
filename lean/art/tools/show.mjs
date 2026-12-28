// Puts pictures and films on the site:
//   node lean/art/tools/show.mjs        then: node scripts/build-pages.mjs
// lean/art/choices.json lists the pictures that were painted in sets. `recommended` is our suggestion, `chosen` is the candidate that the operator chose.
// Only a chosen one goes on the site: a hero at the top of its page, a scene at its step (`step`), a landmark on the page of its Millennium problem.
// The others, for the garden, are in the gallery /pictures/ only (scripts/site-pictures.mjs). An entry without `chosen` is only in the part
// "Waiting for a choice" of the gallery, with all its candidates (site/art/choose/, made new by each run).
// An entry with `closed` was not taken, and the word says why. It is shown nowhere.
// Every folder lean/art/<theme>/film/ goes to site/films/<theme>/.
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import sharp from 'sharp';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..'), ROOT = join(ART, '../..');
const read = (p) => JSON.parse(readFileSync(join(ROOT, p), 'utf8'));
const pictures = read('lean/art/pictures.json'), problems = new Set(read('lean/problems.json').problems.map((p) => p.id));
const PAGES = new Set(['centilean', 'graph']); // pages that are not a proof, with a picture at the top
const small = (from, to) => sharp(from).resize(800, 500).webp({ quality: 80, effort: 6 }).toFile(to);
rmSync(join(ROOT, 'site/art/choose'), { recursive: true, force: true });
mkdirSync(join(ROOT, 'site/art/choose'), { recursive: true });
for (const c of read('lean/art/choices.json')) {
  if (c.closed) continue;
  if (!c.chosen) { for (const n of c.candidates) await small(join(ART, c.theme, c.place, `candidate-${n}.webp`), join(ROOT, `site/art/choose/${c.n}-${n}.webp`)); continue; }
  const key = c.place === 'hero' && (problems.has(c.theme) || PAGES.has(c.theme)) ? c.theme : c.theme === 'millennium' && c.place !== 'hero' ? c.place : `${c.theme}--${c.place}`;
  const scene = c.place.startsWith('scene'), [w, h] = scene ? [1200, 750] : [1600, 1000];
  const from = join(ART, c.theme, c.place, `candidate-${c.chosen}.webp`), to = (end) => join(ROOT, `site/art/${key}${end}.webp`);
  await sharp(from).resize(w, h).webp({ quality: 84, effort: 6 }).toFile(to(''));
  await sharp(from).resize(w / 2, h / 2).webp({ quality: 82, effort: 6 }).toFile(to(`-${w / 2}`));
  pictures[key] = { candidate: `${c.place}:${c.chosen}`, n: c.n, alt: c.alt, ...(c.caption ? { caption: c.caption } : {}), ...(scene ? { on: c.theme, step: c.step } : {}) };
}
writeFileSync(join(ART, 'pictures.json'), `${JSON.stringify(pictures, null, 1)}\n`);
for (const theme of readdirSync(ART).filter((d) => existsSync(join(ART, d, 'film/figure.html')))) {
  mkdirSync(join(ROOT, 'site/films', theme), { recursive: true });
  for (const f of ['film-960.av1.mp4', 'film-960.h264.mp4', 'poster.webp']) copyFileSync(join(ART, theme, 'film', f), join(ROOT, 'site/films', theme, f));
}
copyFileSync(join(ART, 'tools/film.js'), join(ROOT, 'site/film.js'));
