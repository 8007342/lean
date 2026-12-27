// What all pictures of the cards share: numbers as text, words in a row, and the parts of a drawing.
import { esc } from '../site-lib.mjs';

export const upTo = (n) => Array.from({ length: n }, (_, i) => i);
export const dec = (v, n = 3) => v.toFixed(n).replace(/^-(?=[0.]+$)/, '').replace('-', '−'); // no "−0.000", and a real minus sign
export const near = (v, n = 3) => (Number(v.toFixed(n)) === v ? String(v) : dec(v, n));
export const and = (list, word = 'and') => (list.length < 2 ? String(list[0] ?? 'none') : `${list.slice(0, -1).join(', ')} ${word} ${list.at(-1)}`);
export const text = (x, y, s, cls = '', anchor = 'middle') => `<text x="${x}" y="${y}" text-anchor="${anchor}"${cls ? ` class="${cls}"` : ''}>${esc(s)}</text>`;
export const cell = (x, y, w, h, s, cls) => `<rect class="${cls}" x="${x}" y="${y}" width="${w}" height="${h}" rx="4"/>${text(x + w / 2, y + h / 2 + 5, s, 'num')}`;
const sheet = (w, h, label, body) => `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${esc(label)}">${body}</svg>`;
/** A picture. A list [[text alternative, drawing], …] becomes a strip that the reader moves sideways, without a script; on paper it wraps. */
export const draw = (w, h, label, body, caption) => `<figure class="pic">${Array.isArray(body) ? `<div class="strip" role="group" tabindex="0" aria-label="${esc(label)}">${body.map(([l, b]) => sheet(w, h, l, b)).join('')}</div>` : sheet(w, h, label, body)}\n<figcaption>${esc(caption).replace(/`([^`]+)`/g, '<code>$1</code>')}</figcaption></figure>`;
export const lines = (s, most = 40) => s.split(' ').reduce((a, w) => { if (a.length && `${a.at(-1)} ${w}`.length <= most) a[a.length - 1] += ` ${w}`; else a.push(w); return a; }, []);
/** A curve as a path: x from a to b, X and Y give the place in the drawing. */
export const curve = (f, a, b, X, Y, n = 80) => upTo(n + 1).map((i) => a + ((b - a) * i) / n).map((x, i) => `${i ? 'L' : 'M'}${X(x).toFixed(1)} ${Y(f(x)).toFixed(1)}`).join(' ');
/** A line through points [x, y] with a class, closed if `end` is Z. */
export const lineTo = (pts, cls, end = '') => `<path class="${cls}" d="${pts.map(([x, y], i) => `${i ? 'L' : 'M'}${Number(x).toFixed(1)} ${Number(y).toFixed(1)}`).join(' ')}${end}"/>`;
export const dot = (x, y, r = 5) => `<g class="dot"><circle cx="${Number(x).toFixed(1)}" cy="${Number(y).toFixed(1)}" r="${r}"/></g>`;
export const ring = (x, y, r = 5) => `<circle class="pt" cx="${Number(x).toFixed(1)}" cy="${Number(y).toFixed(1)}" r="${r}"/>`;
/** Stops with a reason, for the picture of this type. */
export const refuse = (type) => (why) => { throw new Error(`the picture “${type}”: ${why}`); };
