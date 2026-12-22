// Puts candidates on the site, after the operator has chosen them:
//   node lean/art/tools/choose.mjs erdos-835=1 centilean=2      then: node scripts/build-pages.mjs
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import sharp from 'sharp';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..'), SITE = join(ART, '../../site/art');
const list = JSON.parse(readFileSync(join(ART, 'candidates.json'), 'utf8'));
const chosen = JSON.parse(readFileSync(join(ART, 'pictures.json'), 'utf8'));
mkdirSync(SITE, { recursive: true });
for (const arg of globalThis.process.argv.slice(2)) {
  const [problem, n] = arg.split('=');
  const c = list.find((x) => x.problem === problem && x.n === Number(n));
  if (!c) throw new Error(`no candidate ${arg}`);
  const file = readFileSync(join(ART, problem, `candidate-${n}.webp`));
  writeFileSync(join(SITE, `${problem}.webp`), file);
  await sharp(file).resize(800).webp({ quality: 82, effort: 6 }).toFile(join(SITE, `${problem}-800.webp`));
  chosen[problem] = { candidate: c.n, alt: c.alt };
}
writeFileSync(join(ART, 'pictures.json'), `${JSON.stringify(chosen, null, 1)}\n`);
