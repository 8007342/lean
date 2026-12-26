// The pictures on the cards of Human Needed (openspec/changes/human-proof-cards/design.md, section 4). The data names a type and a few
// starting numbers. Every other number is computed here, or read from the Lean text of the card. Each picture has a caption that
// says the same in words.
import { esc } from './site-lib.mjs';

/** The prime factors of m > 0 in order, each as often as it divides. */
export function factors(m) {
  if (!(m > 0)) throw new Error(`no prime factors for ${m}`);
  const out = [];
  for (let p = 2; m > 1; p++) while (m % p === 0) { out.push(p); m /= p; }
  return out;
}
const primes = (m) => [...new Set(factors(m))];
const upTo = (n) => Array.from({ length: n }, (_, i) => i);
// Functions that a picture may draw, by the name in the data: { at(n, k), sup(n) }, for n > 0.
export const FUNCTIONS = {
  // Erdős 889: the primes that divide n + k and none of n, …, n + k - 1. Such a prime is larger than k when k > 0. So two of
  // them have a product of at least (k + 1)(k + 2), and from the k on where that is more than n + k, no value exceeds 1.
  newPrimes: {
    at: (n, k) => primes(n + k).filter((p) => upTo(k).every((i) => (n + i) % p)).length,
    sup(n) { let most = 0; for (let k = 0; !k || (k + 1) * (k + 2) <= n + k || most < 1; k++) most = Math.max(most, this.at(n, k)); return most; },
  },
};

const and = (list, word = 'and') => (list.length < 2 ? String(list[0] ?? 'none') : `${list.slice(0, -1).join(', ')} ${word} ${list.at(-1)}`);
const text = (x, y, s, cls = '', anchor = 'middle') => `<text x="${x}" y="${y}" text-anchor="${anchor}"${cls ? ` class="${cls}"` : ''}>${esc(s)}</text>`;
const cell = (x, y, w, h, s, cls) => `<rect class="${cls}" x="${x}" y="${y}" width="${w}" height="${h}" rx="4"/>${text(x + w / 2, y + h / 2 + 5, s, 'num')}`;
const draw = (w, h, label, body, caption) => `<figure class="pic"><svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${esc(label)}">${body}</svg>\n<figcaption>${esc(caption)}</figcaption></figure>`;
// Numbers left out by the statement, and the bound, as they stand in the Lean.
const inSet = (lean) => lean.match(/\{(\d+(?:,\s*\d+)*)\}/)?.[1].split(',').map(Number) ?? [];
const below = (lean) => { const m = lean.match(/(\d+) < /); if (!m) throw new Error('no “1 < …” in this Lean'); return Number(m[1]); };

// What each picture needs from the data. `f` is the name of a function above.
const NEEDS = { factors: ['n', 'k'], range: ['n', 'k'], divides: ['n', 'k'], sup: ['f', 'name', 'n', 'to'], outside: ['to'], bound: ['f', 'name', 'from', 'to'], implies: ['if', 'then', 'not'] };
const TYPES = {
  factors({ n, k }) {
    const m = n + k, all = factors(m), one = primes(m), w = 44, x = (i) => 96 + i * 62;
    const body = text(44, 52, `${m} =`, 'big') + all.map((p, i) => { const again = all.indexOf(p) < i; return cell(x(i), 26, w, 40, p, again ? 'out' : 'in') + text(x(i) + w / 2, 86, again ? 'again' : `prime ${one.indexOf(p) + 1}`) + (i ? text(x(i) - 9, 52, '×') : ''); }).join('');
    return [x(all.length), 96, `${m} is ${all.join(' times ')}. Different primes: ${and(one)}.`, body,
      `n = ${n}, k = ${k}: the primes that divide ${m} are ${and(one)}. ${all.length > one.length ? 'A prime that divides more than once counts once. ' : ''}That makes ${one.length}, before the primes of earlier numbers are taken away.`];
  },
  range({ n, k }) {
    const w = Math.min(56, Math.floor(260 / (k + 1)) - 4), x = (i) => 40 + i * (w + 4) + (i === k ? 14 : 0), y = 44;
    const body = text(14, 26, 'i') + text(14, y + 25, 'n + i', '', 'start').replace('x="14"', 'x="2"') + upTo(k).map((i) => text(x(i) + w / 2, 26, i, 'num') + cell(x(i), y, w, 40, n + i, 'in')).join('')
      + cell(x(k), y, w, 40, n + k, 'out') + text(x(k) + w / 2, 104, 'n + k') + (k ? text((x(0) + x(k - 1) + w) / 2, 104, 'the earlier numbers') : '');
    return [x(k) + w + 8, 114, `The earlier numbers are ${and(upTo(k).map((i) => n + i))}. The number ${n + k} is not one of them.`, body,
      `n = ${n}, k = ${k}: range ${k} holds ${and(upTo(k))}. So n + i is ${and(upTo(k).map((i) => n + i), 'or')}. The number n + k = ${n + k} comes after them.`];
  },
  divides({ n, k }) {
    const m = n + k, rows = primes(m), w = 60, x = (i) => 46 + i * (w + 4), y = (r) => 46 + r * 44, kept = rows.filter((p) => upTo(k).every((i) => (n + i) % p));
    const hit = (p) => upTo(k).map((i) => n + i).filter((a) => a % p === 0);
    const body = upTo(k).map((i) => text(x(i) + w / 2, 32, n + i, 'num')).join('') + text(x(k) + 34, 32, 'so it is') + rows.map((p, r) => text(20, y(r) + 23, p, 'big')
      + upTo(k).map((i) => ((n + i) % p ? `<rect class="off" x="${x(i)}" y="${y(r)}" width="${w}" height="36" rx="4"/>${text(x(i) + w / 2, y(r) + 23, 'no')}` : `<rect class="hit" x="${x(i)}" y="${y(r)}" width="${w}" height="36" rx="4"/>${text(x(i) + w / 2, y(r) + 23, 'divides', 'num')}`)).join('')
      + text(x(k) + 34, y(r) + 23, kept.includes(p) ? 'kept' : 'dropped', 'num')).join('');
    return [x(k) + 72, y(rows.length) + 2, rows.map((p) => `${p} divides ${hit(p).length ? and(hit(p)) : 'none of the earlier numbers'}, so it is ${kept.includes(p) ? 'kept' : 'dropped'}.`).join(' '), body,
      `n = ${n}, k = ${k}: the primes that divide ${m} are ${and(rows)}. ${rows.map((p) => (hit(p).length ? `${p} also divides ${and(hit(p))}, so it is dropped.` : `${p} divides none of ${and(upTo(k).map((i) => n + i))}, so it is kept.`)).join(' ')} So v(${n}, ${k}) = ${kept.length}.`];
  },
  sup({ f, name, n, to }) {
    const v = upTo(to + 1).map((k) => FUNCTIONS[f].at(n, k)), most = Math.max(...v), w = 26, x = (k) => 34 + k * w, h = 34, base = 26 + most * h;
    const body = v.map((a, k) => `<rect class="${a === most ? 'hit' : 'in'}" x="${x(k)}" y="${base - a * h}" width="${w - 6}" height="${a * h}"/>${text(x(k) + 10, base - a * h - 5, a, 'num')}${text(x(k) + 10, base + 17, k)}`).join('')
      + `<path class="line" d="M28 ${base} H${x(to + 1)}"/><path class="line dash" d="M28 ${base - most * h} H${x(to + 1)}"/>` + text(14, base + 17, 'k');
    return [x(to + 1) + 6, base + 26, `The values of ${name}(${n}, k) for k from 0 to ${to} are ${v.join(', ')}.`, body,
      `The values ${name}(${n}, k) for k = 0 to ${to}. The dashed line is at the largest one here, ${most}. The supremum looks at every k, also at those after ${to}.`];
  },
  outside({ to }, lean) {
    const out = inSet(lean), per = 7, w = 40, x = (i) => 4 + (i % per) * (w + 4), y = (i) => 4 + Math.floor(i / per) * 40;
    if (!out.length) throw new Error('the picture “outside” needs a set like {0, 1, 2} in the Lean');
    if (out.some((a) => a > to)) throw new Error(`the picture ends at ${to}, before ${Math.max(...out)}`);
    const body = upTo(to + 1).map((i) => cell(x(i), y(i), w, 34, i, out.includes(i) ? 'out' : 'in') + (out.includes(i) ? `<path class="line" d="M${x(i) + 6} ${y(i) + 28} L${x(i) + w - 6} ${y(i) + 6}"/>` : '')).join('');
    return [4 + per * (w + 4), y(to) + 40, `The numbers from 0 to ${to}. Left out are ${and(out)}.`, body, `The theorem speaks about the numbers that are not struck out, and about every number after ${to}. It leaves out ${and(out)}.`];
  },
  bound({ f, name, from, to }, lean) {
    const out = inSet(lean), b = below(lean), list = upTo(to + 1).filter((n) => n >= from && !out.includes(n)), v = list.map((n) => FUNCTIONS[f].sup(n)), h = 34, w = 300 / list.length, x = (i) => 14 + i * w, base = 26 + Math.max(...v) * h;
    if (v.some((a) => a <= b)) throw new Error(`a value in this picture is not more than ${b}`);
    const body = v.map((a, i) => `<rect class="in" x="${x(i).toFixed(1)}" y="${base - a * h}" width="${(w - 5).toFixed(1)}" height="${a * h}"/>${text((x(i) + (w - 5) / 2).toFixed(1), base - a * h - 5, a, 'num')}${text((x(i) + (w - 5) / 2).toFixed(1), base + 17, list[i])}`).join('')
      + `<path class="line" d="M10 ${base} H316"/><path class="line strong" d="M10 ${base - b * h} H316"/>` + text(4, base - b * h + 5, b, 'num') + text(4, base + 17, 'n');
    return [320, base + 26, `For n = ${and(list)}, ${name}(n) is ${and(v)}. Each is more than ${b}.`, body,
      `The height of a bar is ${name}(n), for each n from ${from} to ${to} that is not left out. The thick line is at ${b}. Every bar must go above it: to reach it is not enough. These are examples, not the proof.`];
  },
  implies(p) {
    const row = (y, a, b, cls) => `<rect class="${cls}" x="4" y="${y}" width="312" height="70" rx="8"/>${text(160, y + 28, a, 'num')}${text(160, y + 53, b, cls === 'in' ? 'num' : '')}`;
    return [320, 156, `If ${p.if}, then ${p.then}. If ${p.not}, nothing is claimed.`, row(4, `If ${p.if}`, `then ${p.then}`, 'in') + row(82, `If ${p.not}`, 'the theorem says nothing', 'out'),
      'The theorem is the upper box only.'];
  },
};
/** The picture of a card, or nothing. `lean` is the Lean text on that card. */
export function cardPicture(p, lean) {
  if (!p) return '';
  if (!TYPES[p.type]) throw new Error(`there is no picture “${p.type}”, only ${Object.keys(TYPES).join(', ')}`);
  const missing = NEEDS[p.type].filter((k) => p[k] === undefined);
  if (missing.length) throw new Error(`the picture “${p.type}” needs ${missing.join(', ')}`);
  if (p.f && !FUNCTIONS[p.f]) throw new Error(`the picture “${p.type}”: there is no function “${p.f}” in scripts/human-pictures.mjs, only ${Object.keys(FUNCTIONS).join(', ')}`);
  return draw(...TYPES[p.type](p, lean));
}
