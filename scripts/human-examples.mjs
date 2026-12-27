// Is there anything at all that a theorem speaks about? (openspec/changes/human-proof-cards/design.md, sections 3 and 5.) This file reads
// lean/human/examples.json, checks it against the Lean files, and writes the two places where a reader sees it: the card of the
// whole claim and the theorem page. What is wrong stops the build. It does not run the Lean tests: `lake build` does.
import { execFileSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { join } from 'node:path';
import { find, longest } from './human-cards.mjs';
import { cardPicture } from './human-pictures.mjs';
import { ROOT, REPO, read, esc } from './site-lib.mjs';

const FILE = 'lean/human/examples.json', MOST = 25, SENTENCES = 3;
export const EXAMPLE_KINDS = ['tested', 'trivial', 'none', 'known'], ASKED = 'Is there anything like this?';
export const examples = () => JSON.parse(read(FILE)).examples;

/** The line where a test begins, from 1. `at` must be the beginning of a theorem or an example, and occur once. */
export function testLine(src, at) {
  if (!/^(theorem [^\s:({]+|example)(?=[\s:({]|$)/.test(at)) throw new Error(`“${at}” must begin with “theorem” and its name, or with “example”`);
  const [a, b] = find(src, at);
  if ((a && src[a - 1] !== '\n') || /[\w'.]/.test(src[b] ?? '')) throw new Error(`“${at}” is not the beginning of a theorem or an example`);
  return src.slice(0, a).split('\n').length;
}

/** One entry, checked: { kind, words, picture, tests: [{ file, at, line }] }. */
export function checkExample(id, x) {
  const wrong = [], bad = (why) => wrong.push(`${FILE}: ${id}: ${why}`);
  if (!x) throw new Error(`${FILE}: ${id} has no entry. Say what meets its conditions, or why it needs no test`);
  if (!EXAMPLE_KINDS.includes(x.kind)) bad(`"kind" is ${x.kind}, not one of ${EXAMPLE_KINDS.join(', ')}`);
  const words = x.words ?? '', count = words.split(/(?<=[.?!])\s+/).length;
  if (!words.trim()) bad('"words" is missing');
  if (/[$`*]/.test(words)) bad('"words" is plain text, without $, ` and *');
  if (count > SENTENCES) bad(`${count} sentences, and ${SENTENCES} is the most`);
  if (longest(words).length > MOST) bad(`a sentence of ${longest(words).length} words, and ${MOST} is the most`);
  if (x.kind === 'tested' && !/^Yes\b/.test(words)) bad('the words of a tested example begin with “Yes”');
  if (x.kind === 'trivial' && !/^Only\b/.test(words)) bad('the words of a trivial example begin with “Only”');
  if (x.kind === 'none' && !/^This needs no /.test(words)) bad('the words begin with “This needs no”');
  if (x.kind === 'known' && !/^Yes, but Lean does not check it here\./.test(words)) bad('the words begin with “Yes, but Lean does not check it here.”'); // an example that is known, and not in our Lean
  if (['none', 'known'].includes(x.kind) !== !x.tests?.length) bad(x.kind === 'none' ? 'it needs no test, but names one' : x.kind === 'known' ? 'Lean does not check it, but it names a test' : 'it needs "tests"');
  const tests = (x.tests ?? []).map((t) => {
    try {
      if (!existsSync(join(ROOT, 'lean', t.file))) throw new Error(`there is no file lean/${t.file}`);
      return { ...t, line: testLine(read(`lean/${t.file}`), t.at) };
    } catch (e) { bad(`${t.file}: ${e.message}`); return t; }
  });
  if (wrong.length) throw new Error(wrong.join('\n'));
  return { ...x, tests };
}
/** Every statement has an entry, and every entry a statement. */
export function checkAll(ids, all = examples()) {
  for (const id of ids) checkExample(id, all[id]);
  const more = Object.keys(all).filter((id) => !ids.includes(id));
  if (more.length) throw new Error(`${FILE}: ${more.join(', ')}: there is no such statement`);
}

// The last commit of a test file, so that the line in a link stays right when the file changes later.
const commits = new Map();
const commitOf = (file) => { if (!commits.has(file)) commits.set(file, execFileSync('git', ['-C', ROOT, 'log', '-1', '--format=%H', '--', `lean/${file}`], { encoding: 'utf8' }).trim() || 'main'); return commits.get(file); };
const links = ({ tests }) => tests.map((t, i) => `<a href="${REPO}/blob/${commitOf(t.file)}/lean/${t.file}#L${t.line}">${tests.length > 1 ? `test ${i + 1}` : 'the test'}</a>`).join(', ');
// A short formula stays on one line: no break beside a sign, nor inside brackets with a sine.
const nobody = (x) => (x.kind === 'known' ? 'An AI wrote this from the literature, not a person. No Lean test stands behind it.' : 'An AI decided this, not a person.');
const text = (x, more = '') => `<p>${esc(x.words.replace(/ ([=<>≤≥−+·]) /g, '\u00a0$1\u00a0').replace(/\([^()]*sin[^()]*\)/g, (s) => s.replaceAll(' ', '\u00a0')))}${more}</p>`;

/** The note on the card of the whole claim. `lean` is all the Lean that the statement rests on, for the picture. */
export function exampleNote(id, lean, all = examples()) {
  const x = checkExample(id, all[id]);
  return `<section class="like"><h2>${ASKED}</h2>
${text(x)}
${x.picture ? `${cardPicture(x.picture, lean)}\n` : ''}<p class="small">${x.tests.length ? `An AI wrote this check, and Lean accepted it: ${links(x)}.` : nobody(x)} It does not tell you if the Lean means what the mathematics says.</p></section>`;
}
// A letter of mathematics that stands alone, such as n or ν. The words “a” and “A” do not count, and the class P does not.
const LETTER = /(?<![\p{L}’'])(?![aAP])\p{L}(?![\p{L}’'])/u;
/** The same words on the theorem page, or '' where nothing is known yet. */
export function exampleRow(id, all = examples()) {
  if (!all[id]) return '';
  const x = checkExample(id, all[id]);
  return `${text(x, LETTER.test(x.words) ? ' The letters are those of <a href="#statement">the statement</a>.' : '')}
<p class="small">${x.tests.length ? `This is a check by AI and Lean, not by a person: ${links(x)} in Lean.` : nobody(x)} It does not show that the statement means what its title says.</p>`;
}
