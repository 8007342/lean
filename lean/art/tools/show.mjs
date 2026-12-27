// Puts on the site what the operator has not decided on yet, so that it can be judged there:
//   node lean/art/tools/show.mjs        then: node scripts/build-pages.mjs
// lean/art/choices.json lists the pictures of /pictures/ (scripts/site-pictures.mjs) with the one we recommend. Every candidate goes there. The recommended
// hero of a theorem goes on its page as well, marked "trial" in pictures.json, unless the operator chose a picture for that page earlier.
// Every folder lean/art/<theme>/film/ goes to site/films/<theme>/.
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import sharp from 'sharp';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..'), ROOT = join(ART, '../..');
const read = (p) => JSON.parse(readFileSync(join(ROOT, p), 'utf8'));
const pictures = read('lean/art/pictures.json'), problems = new Set(read('lean/problems.json').problems.map((p) => p.id));
const small = (from, to) => sharp(from).resize(800).webp({ quality: 80, effort: 6 }).toFile(to);
mkdirSync(join(ROOT, 'site/art/choose'), { recursive: true });
for (const c of read('lean/art/choices.json')) {
  const file = (n) => join(ART, c.theme, c.place, `candidate-${n}.webp`);
  for (const n of c.candidates) await small(file(n), join(ROOT, `site/art/choose/${c.n}-${n}.webp`));
  if (c.place !== 'hero' || !problems.has(c.theme) || (pictures[c.theme] && !pictures[c.theme].trial)) continue;
  await sharp(file(c.recommended)).resize(1600, 1000).webp({ quality: 84, effort: 6 }).toFile(join(ROOT, `site/art/${c.theme}.webp`));
  await small(file(c.recommended), join(ROOT, `site/art/${c.theme}-800.webp`));
  pictures[c.theme] = { candidate: `hero:${c.recommended}`, trial: true, alt: c.alt, ...(c.caption ? { caption: c.caption } : {}) };
}
writeFileSync(join(ART, 'pictures.json'), `${JSON.stringify(pictures, null, 1)}\n`);
for (const theme of readdirSync(ART).filter((d) => existsSync(join(ART, d, 'film/figure.html')))) {
  mkdirSync(join(ROOT, 'site/films', theme), { recursive: true });
  for (const f of ['film-960.av1.mp4', 'film-960.h264.mp4', 'poster.webp']) copyFileSync(join(ART, theme, 'film', f), join(ROOT, 'site/films', theme, f));
}
copyFileSync(join(ART, 'tools/film.js'), join(ROOT, 'site/film.js'));
