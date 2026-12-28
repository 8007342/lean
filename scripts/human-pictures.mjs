// The pictures on the cards of Human Needed (openspec/changes/human-proof-cards/design.md, section 4). The data names a type and a few
// starting numbers. Every other number is computed, or read from the Lean text of the card. Each picture has a caption that says the same
// in words.
//
// A new type: an entry { needs, shows, about, draw } in a file of scripts/pictures/, and that file in the list below.
//   needs   the fields that the data must have                 shows   the choices for the field "show", if there is one
//   about   (p) => texts that must stand in the Lean of the card, so that the picture is about it
//   draw    (p, lean) => [width, height, text alternative, svg, caption]; it refuses what it cannot show
import { analysis } from './pictures/analysis.mjs';
import { growth } from './pictures/growth.mjs';
import { distances } from './pictures/distances.mjs';
import { mirrors } from './pictures/mirror.mjs';
import { nearby } from './pictures/nearby.mjs';
import { friction } from './pictures/friction.mjs';
import { film } from './pictures/film.mjs';
import { planeSpin } from './pictures/plane-spin.mjs';
import { certificate } from './pictures/certificate.mjs';
import { draw } from './pictures/base.mjs';
import { finite } from './pictures/finite.mjs';
import { geometry } from './pictures/geometry.mjs';
import { flows } from './pictures/flows.mjs';
import { layered } from './pictures/heights.mjs';
import { limits } from './pictures/limits.mjs';
import { machines } from './pictures/machines.mjs';
import { FUNCTIONS, numbers } from './pictures/numbers.mjs';
import { reductions } from './pictures/reductions.mjs';
import { orand } from './pictures/orand.mjs';
import { completeness } from './pictures/complete.mjs';
import { sat } from './pictures/sat.mjs';
import { polygons } from './pictures/paper.mjs';
import { bars } from './pictures/bars.mjs';
import { lastOfKind } from './pictures/bonse.mjs';
import { polynomial } from './pictures/polynomial.mjs';
import { trees } from './pictures/orchard.mjs';
import { resting } from './pictures/rest.mjs';
import { soldiers } from './pictures/soldiers.mjs';
import { kings } from './pictures/kings.mjs';
import { knight } from './pictures/knight.mjs';
import { ltiles } from './pictures/ltiles.mjs';
import { solitaire } from './pictures/solitaire.mjs';
import { lamps } from './pictures/lamps.mjs';
import { bricks } from './pictures/bricks.mjs';
import { dominoes } from './pictures/dominoes.mjs';
import { nim } from './pictures/nim.mjs';
import { spin } from './pictures/spin.mjs';

export { FUNCTIONS, LAWS, factors, interval, lawAt, primesTo } from './pictures/numbers.mjs';
export const TYPES = { ...numbers, ...geometry, ...analysis, ...finite, ...flows, ...machines, ...spin, ...limits, ...layered, ...reductions, ...resting, ...certificate, ...planeSpin, ...film, ...friction, ...nearby, ...growth, ...mirrors, ...distances, ...trees, ...orand, ...completeness, ...sat, ...polygons, ...polynomial, ...lastOfKind, ...bars, ...soldiers, ...nim, ...kings, ...knight, ...ltiles, ...solitaire, ...lamps, ...bricks, ...dominoes };
const MOST = 2; // pictures on a card
const flat = (s) => s.replace(/\s+/g, ' ');

function one(p, lean) {
  const t = TYPES[p.type];
  if (!t) throw new Error(`there is no picture “${p.type}”, only ${Object.keys(TYPES).join(', ')}`);
  const missing = t.needs.filter((k) => p[k] === undefined);
  if (missing.length) throw new Error(`the picture “${p.type}” needs ${missing.join(', ')}`);
  if (t.shows && !t.shows.includes(p.show)) throw new Error(`the picture “${p.type}”: "show" is ${p.show}, not one of ${t.shows.join(', ')}`);
  if (p.f && ['sup', 'bound'].includes(p.type) && !FUNCTIONS[p.f]) throw new Error(`the picture “${p.type}”: there is no function “${p.f}” in scripts/pictures/numbers.mjs, only ${Object.keys(FUNCTIONS).join(', ')}`);
  for (const s of t.about?.(p) ?? []) if (!flat(lean).includes(s)) throw new Error(`the picture “${p.type}” is about “${s}”, and that is not in this Lean`);
  return draw(...t.draw(p, lean));
}
/** The picture of a card, or two in a list, or nothing. `lean` is the Lean text on that card. */
export function cardPicture(p, lean) {
  if (!p) return '';
  const all = [p].flat();
  if (all.length > MOST) throw new Error(`${all.length} pictures, and ${MOST} is the most`);
  return all.map((x) => one(x, lean)).join('\n');
}
