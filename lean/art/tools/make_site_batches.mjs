// Writes lean/art/batch/site-<n>.json: the pictures of the site, again with the art pipeline (plan/art-pipeline.md), in windows of
// about five pictures each (explore 3 seeds + review + one final: about 100 minutes a window).
//   node lean/art/tools/make_site_batches.mjs
// Each scene keeps the words and counts of its chosen picture (lean/art/candidates.json); only the old style lead is replaced by
// the shared style of the manifest, and the canon descriptions of both characters are added.
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const ART = join(dirname(fileURLToPath(import.meta.url)), '..');
const base = JSON.parse(readFileSync(join(ART, 'batch/fermat-margin.json'), 'utf8'));
const chosen = JSON.parse(readFileSync(join(ART, 'pictures.json'), 'utf8'));
const cands = JSON.parse(readFileSync(join(ART, 'candidates.json'), 'utf8'));
const classics = readFileSync(join(ART, 'tools/blockout_classics.py'), 'utf8');
// erdos-1084 and erdos-835 are drawn by blockout_classics.py since 2026-12-24 (their own scripts painted flat).
const OWN = { centilean: 'lean/art/tools/blockout_centilean.py' };
// Centilean's chosen picture was an edit that removed things from a canon picture; its scene is written anew from its alt text.
const WORDS = {
  centilean: 'Setting: {setting}. At a round wooden table with a teal runner sits {tlatoani}, puzzled and calm, before a chessboard with a few old wooden pieces. The other side of the table is empty: thick soft white fog drifts there instead of an opponent. Beside the board stands {macron}, poking the fog with a long thin stick.',
};

// The scene's own words: the old prompt without its style lead.
function words(prompt) {
  let s = prompt;
  const cut = s.search(/exactly where (it is|they are)\.\s*/);
  if (cut >= 0) s = s.slice(s.indexOf('.', cut) + 1).trim();
  else s = s.replace(/^(Turn|Redraw)[^.]*?style of picture 1[^.]*\.\s*/, '').replace(/^clean dark ink outlines, soft cel shading\.\s*/, '');
  // Keep the old exclusions ("No axolotl, no table"): only the words about text go, the manifest adds its own.
  s = s.replace(/,?\s*no (text|letters|labels|numbers)\b/gi, '').replace(/\bNo (text|letters|labels|numbers)\b[^.]*\./g, '');
  const shown = (w) => new RegExp(w, 'i').test(s.replace(new RegExp(`\\bno ${w}s?\\b`, 'gi'), ''));
  const who = (shown('axolotl') ? ' The axolotl is {tlatoani}.' : '') + (shown('robot') ? ' The robot is {macron}.' : '');
  return `${s}${who}`.replace(/\s+/g, ' ').trim();
}

// Left out: pictures made by the pipeline already, and pictures that are an edit of a canon picture of macron.dev
// (qwen-edit.json from the canon itself, such as centilean), which already have the reference art's richness.
const fromCanon = (k) => cands.find((x) => x.problem === k && x.n === chosen[k].candidate)?.steps?.every((st) => /qwen-edit\.json$/.test(st.workflow));
const CANON_EDITS = new Set(['centilean']); // its picture is the canon picture "Chess Tlatoāni vs Mācron", edited
const keys = Object.keys(chosen).filter((k) => !String(chosen[k].candidate).startsWith('hq:') && !fromCanon(k) && !CANON_EDITS.has(k));
const scenes = keys.map((k) => {
  const c = cands.find((x) => x.problem === k && x.n === chosen[k].candidate);
  if (!c) throw new Error(`${k}: no chosen candidate in candidates.json`);
  const sc = { scene: k, key: k, alt: c.alt, prompt: WORDS[k] ?? words(c.steps[0].prompt) };
  // An indoor scene names its setting, or the painter fills the background with the canon picture's parchment tone
  // (window 2, 2026-12-24). Indoor: drawn by blockout_classics.py after start(), which builds the greenhouse.
  const body = classics.split(`def ${k.replace(/-/g, '_')}(`)[1]?.split('\ndef ')[0];
  if (body && /\bstart\(\)/.test(body) && !sc.prompt.startsWith('Setting:')) sc.prompt = `Setting: {setting}. ${sc.prompt}`;
  if (OWN[k]) sc.blockout = OWN[k];
  else if (!classics.includes(`def ${k.replace(/-/g, '_')}(`)) {
    const f = ['layout.png', 'layout.webp'].map((n) => `lean/art/${k}/${n}`).find((p) => existsSync(join(ART, '../..', p)));
    if (!f) throw new Error(`${k}: no block-out and no layout file`);
    sc.layout = f;
  }
  return sc;
});
const per = Math.ceil(scenes.length / 5);
for (let i = 0; i * per < scenes.length; i++) {
  const m = { ...base, negative: `${base.negative}, picture frame, border, torn paper edge`, about: `Window ${i + 1} of the site's pictures again with the art pipeline: ${base.about}`, blockout: 'lean/art/tools/blockout_classics.py', scenes: scenes.slice(i * per, (i + 1) * per) };
  writeFileSync(join(ART, `batch/site-${i + 1}.json`), `${JSON.stringify(m, null, 2)}\n`);
  console.log(`site-${i + 1}: ${m.scenes.map((s) => s.scene).join(', ')}`);
}
