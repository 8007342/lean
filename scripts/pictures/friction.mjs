// Pictures for the cards about friction and the direction of time (openspec/changes/human-proof-cards/design.md, section 4). The rules are
// those of ../human-pictures.mjs: every number is computed, and a picture that is not about the Lean of its card stops the build.
// Each type gives [width, height, text alternative, drawing, caption].
import { and, dec, lineTo, refuse, text } from './base.mjs';
import { FRAMES, T, backwards, left, name, strip, under } from './film.mjs';
import { arrow, need } from './spin.mjs';

const PI = Math.PI, NU = 0.01, THICK = 0.04, GIVEN = 'PeriodicSolutionOn (Icc 0 T) nu u₀ v p', BACK = 'PeriodicSolutionOn (Icc 0 T) nu (fun x => -v x T) (fun x t => -v x (T - t)) q';
/** Sliding layers that friction slows: `shearVel` in lean/LeanBoard/EulerReverse/Test.lean. */
export const layers = (nu) => (x, y, t) => [left(nu, t) * Math.sin(2 * PI * y), 0];
/** A leaf at the height 0.2 that these layers carry, from the place 0.1. */
export const drifting = (nu) => (t) => [0.1 + (Math.sin(0.4 * PI) * (1 - left(nu, t))) / (4 * PI ** 2 * nu), 0.2];
/** A steady wind, as in `wind_reverses`, and a leaf in it. */
export const WIND = [1, 0.5];
export const blown = (t) => [0.2 + WIND[0] * t, 0.3 + WIND[1] * t];
/** The stirring of the layers: the integral over the box of the squared speed without the mean, which is 0 here. */
export const stirring = (nu, t) => left(nu, t) ** 2 / 2;
/** The factor of the theorem `comes_to_rest`: at the time t at most so much of the stirring is left. */
export const factor = (nu, t) => Math.exp(-8 * PI ** 2 * nu * t);

const heads = (back) => `${text(6, 14, 'the film', 'num', 'start')}${under(112, FRAMES.map((t) => `t = ${name(t)}`))}${text(6, 144, back, 'num', 'start')}${under(242, FRAMES.map((t) => name(T - t)))}`, TIMES = 'run backwards: the times that it shows';
function fading(_, lean) {
  need('fading', lean, GIVEN, BACK); const v = layers(THICK), leaf = drifting(THICK);
  return [320, 254, 'Two strips of film. Above, layers slide, and their arrows get shorter. Below, the same pictures in the opposite order, with all arrows turned. There the arrows get longer.', heads(TIMES) + strip(32, v, leaf) + strip(162, backwards(v, T), (t) => leaf(T - t)),
    `Sliding layers with friction, ν = ${THICK} and T = ${name(T)}. The dot is a leaf. Above, the arrows get shorter. Below, they get longer, although nobody stirs.`];
}
function steady(_, lean) {
  need('steady', lean, BACK, '∃ c, ∀ t ∈ Icc 0 T, ∀ x, v x t = c'); const v = () => WIND;
  return [320, 254, 'Two strips of film. Above, all arrows are the same at every place and every time, and a leaf moves up to the right. Below, all arrows are turned, and the leaf goes back.', heads(TIMES) + strip(32, v, blown) + strip(162, backwards(v, T), (t) => blown(T - t)),
    `A steady wind: every arrow is the same vector c = (${WIND.join(', ')}). The leaf moves, but nothing is stirred. Friction has nothing to slow down.`];
}
function bars(_, lean) {
  need('bars', lean, GIVEN, '0 < nu'); const times = [0, 0.5, 1, 1.5, 2], X = (t) => 44 + 116 * t, Y = (v) => 126 - 200 * v, all = times.map((t) => stirring(NU, t));
  return [320, 156, `Five bars that get shorter. The stirring is ${and(all.map((v) => dec(v, 2)))} at the times ${and(times.map(String))}.`, lineTo([[14, Y(0)], [306, Y(0)]], 'off') + times.map((t, i) => `<rect class="in" x="${X(t) - 14}" y="${dec(Y(all[i]), 1)}" width="28" height="${dec(Y(0) - Y(all[i]), 1)}"/>` + text(X(t), dec(Y(all[i]) - 7, 1), dec(all[i], 2), 'num') + text(X(t), 144, i ? String(t) : 't = 0')).join(''),
    `The stirring of sliding layers over time, with ν = ${NU}. It is the integral over one box of the squared speed, after the mean wind is taken away. Friction uses it up.`];
}
function squeeze(_, lean) {
  need('squeeze', lean, '0 < nu', GIVEN, BACK, '∃ c, ∀ t ∈ Icc 0 T, ∀ x, v x t = c'); const k = factor(NU, 1), all = [1, k, k * k], W = 170, Y = (i) => 30 + 58 * i; if (!(k < 1)) refuse('squeeze')('the factor must be below 1');
  const names = ['at the start', 'at the end', 'at the start again'], say = ['all of it', `at most ${dec(k, 2)} of it`, `at most ${dec(k * k, 2)} of it`];
  return [320, 188, `Three bars. The stirring at the start is 1. At the end it is at most ${dec(k, 2)} of that. By the film run backwards it is at the start at most ${dec(k * k, 2)} of itself.`, all.map((v, i) => text(8, Y(i) - 8, names[i], 'num', 'start') + `<rect class="${i === 2 ? 'hit' : 'in'}" x="8" y="${Y(i)}" width="${dec(W * v, 1)}" height="20"/>` + text(8 + W * v + 10, Y(i) + 15, say[i], '', 'start')).join('') + [['forwards', 0], ['backwards', 1]].map(([s, i]) => arrow([292, Y(i) + 12], [292, Y(i) + 56], 'line strong') + text(284, Y(i) + 40, s, '', 'end')).join(''),
    `Why nothing can be stirred, with ν = ${NU} and T = 1. Friction shrinks the stirring in both directions of the film. So the stirring at the start would be smaller than itself. Only 0 can do that.`];
}
export const friction = Object.fromEntries(Object.entries({ fading, steady, bars, squeeze }).map(([k, draw]) => [k, { needs: [], draw }]));
