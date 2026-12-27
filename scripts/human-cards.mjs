// The cards of Human Needed (openspec/changes/human-proof-cards/design.md, section 5): one question on one page, with all
// that it needs. This file reads lean/human/<id>.json, checks it against the Lean files, and marks pieces in both texts.
// What is wrong stops the build, with a message that says where. The pages are made in site-review.mjs.
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { ROOT, read } from './site-lib.mjs';
import { cardPicture } from './human-pictures.mjs';

export const KINDS = { definition: 'a definition', piece: 'a piece of the claim', whole: 'the whole claim', source: 'the source' };
/** How much a trap matters in this statement: a word that the reader sees, never only a colour. */
export const LEVELS = { easy: 'Easy to miss', changes: 'This changes the meaning' };
const COLOURS = ['a', 'b', 'c']; // .m-a, .m-b and .m-c in site/review.css
const MOST = 25, WARNINGS = 2; // words in a sentence; warnings on a card
const file = (id) => `lean/human/${id}.json`;
export const common = () => JSON.parse(read('lean/human/common.json'));
/** The cards of a theorem as written, or null when they are not written yet. */
export const cardData = (id) => (existsSync(join(ROOT, file(id))) ? JSON.parse(read(file(id))) : null);

const MARK = /\[\[([a-z])\|([\s\S]*?)\]\]/g;
/** The words of a text without marks and formulas: a formula or a piece of code counts as one word. */
export const bare = (s) => s.replace(MARK, '$2').replace(/\$[^$]+\$|`[^`]+`/g, 'X');
export const longest = (s) => bare(s).split(/(?<=[.?!][”’)]?)\s+/).map((x) => x.split(/\s+/).filter((w) => /[\p{L}\p{N}]/u.test(w))).sort((a, b) => b.length - a.length)[0];

// Where a piece stands in the Lean text, each time: [start, end). Spaces and line breaks count as the same.
function where(text, piece) {
  const [, before, inside, after] = piece.match(/^([\s\S]*?)\[\[([\s\S]+)\]\]([\s\S]*)$/) ?? [null, '', piece, ''];
  const pattern = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&').replace(/\s+/g, '\\s+');
  const all = [...text.matchAll(new RegExp(`(${pattern(before)})(${pattern(inside)})${pattern(after)}`, 'gu'))].map((m) => [m.index + m[1].length, m.index + m[1].length + m[2].length]);
  if (!all.length) throw new Error(`“${piece}” is not in the Lean`);
  return all;
}
/** Where a piece to mark stands: it must occur once. `: [[ℕ∞]] :=` marks only what is in the brackets; the rest says which one is meant. */
export function find(text, piece) {
  const all = where(text, piece);
  if (all.length > 1) throw new Error(`“${piece}” occurs ${all.length} times in the Lean: take more of the text, and put [[ ]] around the part to mark`);
  return all[0];
}

// Each stretch that must be marked on some card, as [start, end, what a message calls it].
const blank = (s) => s.replace(/\/-[\s\S]*?-\/|--.*$/gm, (c) => c.replace(/\S/g, ' '));
function stretches(text, from, pieces) {
  const code = blank(text), out = [], add = (a, b) => {
    const s = code.slice(a, b);
    if (/[\p{L}\p{N}]/u.test(s)) out.push([a + s.search(/\S/), a + s.trimEnd().length, s.trim().replace(/\s+/g, ' ')]);
  };
  // The name of a theorem says nothing, and the head of a definition is not its body.
  const start = from === 'statement' ? code.match(/^\s*theorem \S+/)?.[0].length ?? 0 : (code.match(/:=|\bwhere\b/)?.index ?? 0);
  for (let a = start; a < code.length;) { const b = (code.indexOf('\n', a) + 1) || code.length; add(a, b); a = b; }
  if (from === 'statement') { // also each piece of lean/review-guide.json, because one line can hold two hypotheses
    const at = [...text].length === text.length ? [...text.matchAll(/\S/g)].map((m) => m.index) : [];
    let i = 0;
    for (const p of at.length ? pieces : []) { const n = p.replace(/\s/g, '').length; add(Math.max(at[i], start), at[i + n - 1] + 1); i += n; }
  }
  return out;
}

/** The cards, checked, each with { n, of, text, found, uses, deeper, miss, pic }. `code` is what lean(id) in site-review.mjs gives,
 *  `pieces` the Lean pieces and `readings` the definitions of lean/review-guide.json. Everything that is wrong is said at once. */
export function checkCards(data, { id, code, pieces, readings, shared = common() }) {
  const texts = new Map([['statement', code.claim], ...code.defs.map((d) => [d.name, d.body])]);
  const byName = new Map(code.defs.map((d) => [d.name, d])), marked = new Map([...texts.keys()].map((k) => [k, []])), wrong = [];
  if (data.id !== id) wrong.push(`"id" is ${data.id}, not ${id}`);
  const cards = data.cards.map((c, i) => {
    const bad = (why) => { wrong.push(`card ${i + 1} (${c.title ?? 'no title'}): ${why}`); }, attempt = (f, other) => { try { return f(); } catch (e) { bad(e.message); return other; } };
    for (const k of ['title', 'math', 'explain', 'ask']) if (!c[k]?.trim()) bad(`"${k}" is missing`);
    if (!KINDS[c.kind]) bad(`"kind" is ${c.kind}, not one of ${Object.keys(KINDS).join(', ')}`);
    if (!/\?$/.test(c.ask ?? '') || /[$*]|\[\[/.test(c.ask)) bad('"ask" must end in a question mark and have no $, because it is also sent as plain text');
    // A question asks what the Lean says, and not if our words are easy to follow; and no card argues for "yes" (writing.md, rules 1 and 2).
    if (/\b(?:clear|obvious|evident|easy to see|you see|you agree)\b/i.test(c.ask)) bad('"ask" asks if something is clear. Ask about one thing that a wrong Lean would fail');
    if (/\bwhy (?:it|this) (?:holds|is true)\b/i.test(c.explain)) bad('"explain" says why the claim is true. A card says only what the Lean means');
    const from = c.lean?.from, text = texts.get(from);
    if (!text) { bad(`there is no definition “${from}” in this statement, only ${[...texts.keys()].join(', ')}`); return c; }
    const found = Object.entries(c.lean.mark ?? {}).flatMap(([letter, p]) => [p].flat().map((piece) => attempt(() => [...find(text, piece), letter]))).filter(Boolean).sort((a, b) => a[0] - b[0]);
    found.forEach((f, j) => { if (j && f[0] < found[j - 1][1]) bad(`the marks ${found[j - 1][2]} and ${f[2]} overlap in the Lean`); });
    const letters = (list) => [...new Set(list)].sort().join(', '), [m, l] = [letters([...(c.math ?? '').matchAll(MARK)].map((x) => x[1])), letters(Object.keys(c.lean.mark ?? {}))];
    if (m !== l) bad(`the mathematics has the marks ${m || 'none'}, the Lean has ${l || 'none'}: both sides need the same letters`);
    if (!l && (c.kind === 'definition' || c.kind === 'piece')) bad('nothing is marked');
    const plain = l.split(', ').filter((x) => x && !COLOURS.includes(x));
    if (plain.length) bad(`the mark ${plain.join(', ')} has no colour in site/review.css, so nobody sees it. There are ${COLOURS.join(', ')}; one letter may mark two places`);
    marked.get(from).push(...found);
    if (c.miss?.length > WARNINGS) bad(`${c.miss.length} warnings, and ${WARNINGS} is the most`);
    const miss = (c.miss ?? []).map((w) => {
      const name = w.common ?? w.words, trap = w.common ? shared.traps[w.common] : w;
      for (const k of ['words', 'here']) if (!w[k]?.trim()) bad(`the warning ${name} needs "${k}"`);
      if (w.words) attempt(() => where(text, w.words));
      if (!trap) bad(`there is no warning “${w.common}” in lean/human/common.json`); else if (!trap.text?.trim()) bad(`the warning ${name} needs "common" or its own "text"`);
      if (!LEVELS[w.level ?? 'easy']) bad(`the warning ${name}: "level" is ${w.level}, not one of ${Object.keys(LEVELS).join(', ')}`);
      return { words: w.words, text: trap?.text ?? '', here: w.here ?? '', level: w.level ?? 'easy' };
    });
    for (const s of [c.title, c.math, c.explain, c.ask, c.unsure, ...miss.flatMap((w) => [w.text, w.here])].filter(Boolean)) {
      const w = longest(s);
      if (w.length > MOST) bad(`a sentence of ${w.length} words, and ${MOST} is the most: “${w.slice(0, 6).join(' ')} …”`);
    }
    const pic = attempt(() => cardPicture(c.picture, text), '');
    // A picture on each card but the last, or "noPicture" with the reason why none would be honest. The reader does not see the reason.
    if (c.picture && c.noPicture !== undefined) bad('it has a "picture" and also "noPicture"');
    if (!c.picture && c.kind !== 'source' && !(typeof c.noPicture === 'string' && c.noPicture.trim().split(/\s+/).length >= 5)) bad('it needs a "picture", or "noPicture" with the reason why none shows the marked part');
    // The definitions that the marked Lean uses are open on the card, and all others that it rests on are closed.
    const near = new Set((found.length ? found.map(([a, b]) => text.slice(a, b)) : [text]).flatMap((s) => code.uses(s, from))), all = new Set();
    const add = (list) => { for (const d of list) if (d.name !== from && !all.has(d)) { all.add(d); add(code.uses(d.body, d.name)); } };
    add(code.uses(text, from));
    for (const d of [...all, byName.get(from)].filter(Boolean)) if (!readings[d.key]) bad(`the definition ${d.name} has no reading: add “${d.key}” to "definitions" in lean/review-guide.json`);
    return { ...c, n: i + 1, of: data.cards.length, text, found, miss, pic, uses: [...near], deeper: [...all].filter((d) => !near.has(d)) };
  });
  for (const [from, text] of texts) {
    if (from !== 'statement' && !marked.get(from).length) { wrong.push(`the definition ${from} is on no card. Add a card with "lean": { "from": "${from}", … }`); continue; }
    for (const [a, b, s] of stretches(text, from, pieces)) if (!marked.get(from).some(([x, y]) => x < b && y > a)) wrong.push(`nothing is marked on any card in this part of ${from === 'statement' ? 'the statement' : `the definition ${from}`}: ${s}`);
  }
  if (wrong.length) throw new Error([...new Set(wrong)].map((w) => `${file(id)}: ${w}`).join('\n'));
  return cards;
}

/** Named hypotheses `(hx : …)` of the statement that no card of the kind "definition" or "piece" marks. The card for the whole claim does not
 *  count: it marks everything at once, and then nobody asks about this one. Not an error, because one card may well ask about it in words. */
export function unasked(cards, claim) {
  const code = blank(claim), marks = cards.filter((c) => c.lean.from === 'statement' && (c.kind === 'piece' || c.kind === 'definition')).flatMap((c) => c.found), out = [];
  for (const m of code.matchAll(/\((h[^\s:()]*(?:\s+h[^\s:()]*)*)\s*:(?!=)/gu)) {
    let end = m.index, depth = 0;
    do { if (code[end] === '(') depth++; if (code[end] === ')') depth--; end++; } while (depth && end < code.length);
    if (!marks.some(([a, b]) => a < end && b > m.index)) out.push(code.slice(m.index, end).replace(/\s+/g, ' '));
  }
  return out;
}

// A browser does not say that a <mark> begins, so words that only a screen reader finds stand at both ends.
const unseen = (s) => `<span class="vh">${s}</span>`, ends = (letter) => unseen(` (end of ${letter}) `);
const open = (letter, first, tie = '') => `<mark class="m-${letter}">${first ? `${unseen('mark ')}<b>${letter}</b>${unseen(': ')}${tie}` : ''}`;
/** The mathematics with its marks; `inline` writes the text between them. &#8288; keeps the letter on the line of its first word. */
export const markMath = (s, inline) => s.split(/(\[\[[a-z]\|[\s\S]*?\]\])/).map((x) => { const m = x.match(/^\[\[([a-z])\|([\s\S]*)\]\]$/); return m ? `${open(m[1], true, '&#8288;')}${inline(m[2])}${ends(m[1])}</mark>` : inline(x); }).join('');

/** Coloured Lean with marks. The colours stand in <span>s, and a mark may begin or end inside one, so it is closed before each tag
 *  and opened again after it. Line breaks and the spaces that begin a line are not marked. */
export function markLean(html, text, found) {
  const src = text.trimEnd(), m = html.match(/^(<pre[^>]*>(?:<code>)?)([\s\S]*?)((?:<\/code>)?<\/pre>\s*)$/), named = new Set();
  let i = 0, now = null, out = '';
  const close = () => { if (now) out += `${i === now[1] ? ends(now[2]) : ''}</mark>`; now = null; };
  for (const [t] of m[2].matchAll(/<[^>]+>|&#?\w+;|[\s\S]/g)) {
    if (t.length > 1 && t[0] === '<') { close(); out += t; continue; }
    const want = /^\s*$/.test(src.slice(src.lastIndexOf('\n', i - 1) + 1, i + 1)) || src[i] === '\n' ? null : found.find(([a, b]) => i >= a && i < b);
    if (want !== now) { close(); if (want) { out += open(want[2], !named.has(want)); named.add(want); now = want; } }
    out += t; i++;
  }
  close();
  if (i !== src.length) throw new Error('the coloured Lean is not the Lean: marks would be in the wrong place');
  return m[1] + out + m[3];
}

const GAP = 3, HEAD = 6; // so many lines in a row are worth leaving out; so many lines stay where nothing is marked
/** The first line of a long Lean text and the lines around its marks, or null when nothing is worth leaving out. `html` is what markLean gives:
 *  it closes everything at a line break, so whole lines can go. */
export function around(html, text, found) {
  const L = text.trimEnd().split('\n'), line = (i) => text.slice(0, i).split('\n').length - 1, keep = new Set(found.length ? [0] : L.keys().filter((i) => i < HEAD));
  // A neighbour that is a remark does not help, and half a remark confuses.
  const code = blank(text).split('\n'), near = (i) => { if (code[i]?.trim()) keep.add(i); };
  for (const [a, b] of found) { const [p, q] = [line(a), line(b - 1)]; near(p - 1); near(q + 1); for (let i = p; i <= q; i++) keep.add(i); }
  const [, head, body, tail] = html.match(/^(<pre[^>]*>(?:<code>)?)([\s\S]*?)((?:<\/code>)?<\/pre>\s*)$/), rows = body.split('\n'), out = [];
  if (rows.length !== L.length) throw new Error('the coloured Lean has other lines than the Lean');
  let gone = 0;
  for (let i = 0; i < L.length;) {
    let j = i; while (j < L.length && !keep.has(j)) j++;
    if (j - i >= GAP) { out.push(`<span class="gap">… ${j - i} lines left out …</span>`); gone += j - i; i = j; } else out.push(rows[i++]);
  }
  return gone ? head + out.join('\n') + tail : null;
}

// node scripts/human-cards.mjs [<file.json> …]     checks these files, or all in lean/human/, and says all that is wrong
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2), files = args.length ? args : readdirSync(join(ROOT, 'lean/human')).filter((f) => !['common.json', 'examples.json'].includes(f)).map((f) => join(ROOT, 'lean/human', f));
  import('./site-review.mjs').then(({ guide, lean }) => { // later, because that file needs this one
    const g = guide();
    for (const f of files) try {
      const data = JSON.parse(readFileSync(f, 'utf8')), t = g.theorems.find((x) => x.id === data.id);
      if (!t) throw new Error(`${f}: “${data.id}” is not in lean/review-guide.json`);
      const code = lean(t.id), cards = checkCards(data, { id: t.id, code, pieces: t.lines.map(([c]) => c), readings: g.definitions });
      console.log(`${file(data.id)}: ok, ${cards.length} cards`);
      for (const h of unasked(cards, code.claim)) console.log(`${file(data.id)}: warning: no card but that of the whole claim marks the condition ${h}`);
    } catch (e) { console.error(e.message); process.exitCode = 1; }
  });
}
