// Puts candidates on the site, after the operator has chosen them:
//   node lean/art/tools/choose.mjs erdos-835=1 centilean=2      then: node scripts/build-pages.mjs
//   node lean/art/tools/choose.mjs fermat-margin=hq:fermat-margin-1638-40
// A number picks from lean/art/candidates.json (the earlier pictures); `hq:<id>` picks a render of the art pipeline from a
// lean/art/<group>/candidates-hq.json (plan/art-pipeline.md), which is then marked chosen there.
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import sharp from 'sharp';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..'), SITE = join(ART, '../../site/art');
const ROOT = join(ART, '../..');
const list = JSON.parse(readFileSync(join(ART, 'candidates.json'), 'utf8'));
const chosen = JSON.parse(readFileSync(join(ART, 'pictures.json'), 'utf8'));
const hqFiles = readdirSync(ART).map((d) => join(ART, d, 'candidates-hq.json')).filter((f) => existsSync(f));
const hq = new Map(hqFiles.map((f) => [f, JSON.parse(readFileSync(f, 'utf8'))]));
const day = new Date().toISOString().slice(0, 10);
mkdirSync(SITE, { recursive: true });
for (const arg of globalThis.process.argv.slice(2)) {
  const [problem, pick] = arg.split('=');
  let file, entry;
  if (pick?.startsWith('hq:')) {
    const id = pick.slice(3);
    const found = [...hq].map(([f, rs]) => [f, rs.find((r) => r.id === id)]).find(([, r]) => r);
    if (!found) throw new Error(`no pipeline candidate ${id}`);
    const [, c] = found;
    if (c.key !== problem) throw new Error(`${id} was made for ${c.key}, not ${problem}`);
    if (/reject/i.test(c.faults ?? '')) throw new Error(`${id} was rejected in review: ${c.faults}`);
    file = readFileSync(join(ROOT, c.file));
    for (const rs of hq.values()) for (const r of rs) if (r.key === problem) r.chosen = r.id === id ? `by the operator, ${day}` : false;
    entry = { candidate: `hq:${id}`, alt: c.alt };
  } else {
    const c = list.find((x) => x.problem === problem && x.n === Number(pick));
    if (!c) throw new Error(`no candidate ${arg}`);
    file = readFileSync(join(ART, problem, `candidate-${pick}.webp`));
    entry = { candidate: c.n, alt: c.alt };
  }
  const meta = await sharp(file).metadata();
  if (meta.width !== 1600 || meta.height !== 1000) throw new Error(`${arg}: the site's pictures are 1600x1000, this is ${meta.width}x${meta.height}`);
  writeFileSync(join(SITE, `${problem}.webp`), file);
  await sharp(file).resize(800).webp({ quality: 82, effort: 6 }).toFile(join(SITE, `${problem}-800.webp`));
  chosen[problem] = entry;
}
writeFileSync(join(ART, 'pictures.json'), `${JSON.stringify(chosen, null, 1)}\n`);
for (const [f, rs] of hq) writeFileSync(f, `${JSON.stringify(rs, null, 2)}\n`);
