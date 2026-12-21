// Draws every PNG icon from site/favicon.svg: node scripts/make-icons.mjs
// Run it by hand after changing the drawing, and commit the results. `sharp` comes with wrangler.
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import sharp from 'sharp';
import { ROOT } from './site-lib.mjs';

const svg = readFileSync(join(ROOT, 'site/favicon.svg'), 'utf8');
const TILE = '#123E42';
// Phones cut their own corners, so these icons fill the square. A maskable icon keeps to the middle 80%.
const square = svg.replace(' rx="14"', '');
const draw = async (source, size, path, inner = size) => {
  const art = await sharp(Buffer.from(source), { density: (72 * inner) / 64 }).resize(inner, inner).png().toBuffer();
  await sharp({ create: { width: size, height: size, channels: 4, background: inner < size ? TILE : '#0000' } })
    .composite([{ input: art, gravity: 'centre' }]).png({ compressionLevel: 9 }).toFile(join(ROOT, path));
};
await draw(svg, 48, 'site/favicon.png');
await draw(square, 180, 'site/apple-touch-icon.png');
await draw(svg, 48, 'web/favicon.png');
for (const n of [192, 512]) {
  await draw(square, n, `web/icons/Icon-${n}.png`);
  await draw(square, n, `web/icons/Icon-maskable-${n}.png`, Math.round(n * 0.8));
}
