// Shared by the page generators: the page shell with its menu, themes, and the motifs.
import { existsSync, readFileSync, readdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

export const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
export const REPO = 'https://github.com/8007342/lean';
export const read = (p) => readFileSync(join(ROOT, p), 'utf8');
// All files of a proof, below lean/LeanBoard/: the main file, its lemmas in Proofs/<module>/, and every other file of
// ours that these import, as Proofs/Sperner.lean does with Sperner/*.lean. Another theorem's proof is not a part.
function allFiles(module) {
  const base = 'lean/LeanBoard', dir = `Proofs/${module}`;
  const out = [`${dir}.lean`, ...(existsSync(join(ROOT, base, dir)) ? readdirSync(join(ROOT, base, dir)).filter((f) => f.endsWith('.lean')).sort().map((f) => `${dir}/${f}`) : [])];
  const own = out.length;
  for (let i = 0; i < out.length; i++) for (const [, m] of read(`${base}/${out[i]}`).matchAll(/^import LeanBoard\.(?!Proofs\.|Defs\.|Statements\.)([\w.]+)$/gm)) {
    const f = `${m.replace(/\./g, '/')}.lean`;
    if (!out.includes(f)) out.push(f);
  }
  return [...out.slice(0, own), ...out.slice(own).sort()].map((f) => `${base}/${f}`);
}
// The proof that a file of lemmas belongs to. LeanBoard/X/ holds the lemmas of Proofs/X.lean. Two proofs can share a folder with
// another name, as those of LeanBoard/NS3D do: then a file belongs to the first of them, in the order of lean/problems.json.
let owners;
export function ownerOf(path) {
  if (!owners) {
    owners = { board: JSON.parse(read('lean/problems.json')).problems.map((p) => p.module).filter(Boolean), of: {} };
    for (const m of owners.board) for (const f of allFiles(m)) owners.of[f] ??= m;
  }
  const [, , part, top] = path.replace(/\.lean$/, '').split('/');
  return part === 'Proofs' ? top : owners.board.includes(part) ? part : owners.of[path] ?? part;
}
// The files that belong to a proof, and those that it takes from the proofs of other theorems: { module: [path, …] }.
export const proofFiles = (module) => allFiles(module).filter((f) => ownerOf(f) === module);
export function borrowed(module) {
  const out = {};
  for (const f of allFiles(module)) if (ownerOf(f) !== module) (out[ownerOf(f)] ??= []).push(f);
  return out;
}
export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
// Not toLocaleDateString: a Node without British language data writes American dates, and then the pages differ between computers.
const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
export const day = (iso) => { const d = new Date(iso); return `${d.getUTCDate()} ${MONTHS[d.getUTCMonth()]} ${d.getUTCFullYear()}`; };

// Contrast ratio of two #rrggbb colours (WCAG 2).
export function contrast(a, b) {
  const lum = (h) => {
    const [r, g, bl] = [1, 3, 5].map((i) => parseInt(h.slice(i, i + 2), 16) / 255)
      .map((c) => (c <= 0.03928 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4));
    return 0.2126 * r + 0.7152 * g + 0.0722 * bl;
  };
  const [x, y] = [lum(a), lum(b)].sort((p, q) => q - p);
  return (x + 0.05) / (y + 0.05);
}
// The page backgrounds that an accent colour may sit on (see site.css).
export const SURFACES = { light: ['#ffffff', '#f5f6f8'], dark: ['#191919', '#232426'] };

export const themes = () => JSON.parse(read('lean/themes.json'));
export const programme = () => JSON.parse(read('lean/programme.json'));
// Famous theorems that others have proved, in Lean too, and that are not proved here: one page each at /known/<id>/.
export const landmarks = () => JSON.parse(read('lean/landmarks.json'));
export const ELSEWHERE = { id: 'elsewhere', label: 'Proved in Lean elsewhere, not here' };

// Whether a formal proof exists elsewhere, in fixed words ("elsewhere.formal" in lean/problems.json).
export const FORMAL = {
  none: 'No other Lean proof found',
  part: 'Partly proved in Lean elsewhere',
  stronger: 'A stronger result is proved in Lean elsewhere',
  exists: 'Already proved in Lean elsewhere',
  unknown: 'Not searched yet',
};

// A problem's status, in the words the site uses. One place, so cards, pages and the menu agree.
export function status(p) {
  if (p.millennium) return { id: 'millennium', label: 'Not proved here' };
  const level = p.check?.level;
  if (level === 'kernel-checked') return { id: 'checked', label: 'Checked by Lean here' };
  if (level === 'unfinished') return { id: 'pending', label: 'Full check pending' };
  if (level === 'stale') return { id: 'stale', label: 'Check out of date' };
  if (level) return { id: 'rejected', label: 'Not accepted yet' };
  if (p.module) return { id: 'progress', label: 'In progress' };
  return { id: 'new', label: 'Not started' };
}

// The inline style that gives a page or card its colours.
export const accentStyle = (t) => `--a:${t.accent};--ad:${t.accentDark}`;

// The motif of a problem: a small hand-written drawing, with its caption as text alternative.
export function motif(t) {
  let svg;
  try { svg = read(`lean/motifs/${t.motif}.svg`); } catch { svg = read('lean/motifs/generic.svg'); }
  return svg.replace(/^<svg [^>]*>/, `<svg viewBox="0 0 160 100" role="img" aria-label="${esc(t.caption ?? 'A drawing')}" focusable="false">`).trim();
}

// The picture of a problem or page, if the operator has chosen one: lean/art/pictures.json. Files: site/art/<key>.webp, 1600 x 1000,
// and <key>-800.webp. A picture tells the story; the drawing (motif) has the exact mathematics, so a page keeps both.
let chosen;
export const pictures = () => (chosen ??= JSON.parse(read('lean/art/pictures.json')));
export function picture(key, sizes, lazy = false) {
  const p = pictures()[key];
  return p ? `<img src="/art/${key}-800.webp" srcset="/art/${key}-800.webp 800w, /art/${key}.webp 1600w" sizes="${sizes}" width="1600" height="1000" alt="${esc(p.alt)}"${lazy ? ' loading="lazy"' : ''}>` : '';
}
// The top of a page: the chosen picture above the title, or the drawing beside it.
export function hero(key, t, text) {
  const pic = picture(key, '(min-width:50rem) 48rem, 100vw');
  const under = pictures()[key]?.caption;
  return pic ? `<figure class="scene">${pic}${under ? `<figcaption>${esc(under)}</figcaption>` : ''}</figure><div class="under">${text}</div>` : `<div class="hero"><div class="motif">${motif(t)}</div><div>\n${text}</div></div>`;
}
// The pictures inside a proof, for one step: right under its title, so that no picture stands between a formula and its Lean text.
export const stepPictures = (id, step) => Object.entries(pictures()).filter(([, p]) => p.on === id && p.step === step).map(([key, p]) => `<figure class="scene"><img src="/art/${key}-600.webp" srcset="/art/${key}-600.webp 600w, /art/${key}.webp 1200w" sizes="(min-width:50rem) 40rem, 100vw" width="1200" height="750" alt="${esc(p.alt)}" loading="lazy"><figcaption>${esc(p.caption)}</figcaption></figure>`).join('');
// The drawing, further down, for a page whose top is a picture.
export const drawing = (key, t) => (pictures()[key] ? `<figure class="drawing"><div class="motif">${motif(t)}</div><figcaption class="small">${esc(t.caption)}</figcaption></figure>` : '');

// Everything the menu lists. set() is called once, with the problems of this build. Its `pages` lists the pages of
// EXTRA that this build makes: the menu links only those, so it never leads to a page that is not there.
let site = null;
export const set = (s) => { site = s; };
export const get = () => site;
export const WORKBENCHES = ['lean/measures.json', 'lean/fermat-margin.json'];
const HUMAN = '/human-needed/';
const EXTRA = [[HUMAN, 'Human Needed'], ['/findings/', 'Findings'], ['/graph/', 'Map of the theorems'], ['/pictures/', 'Pictures and films']];

// The way from a claim to a statement a mathematician can rely on. The menu shows it as four marks, filled when done.
// It says nothing about difficulty, and a Millennium problem has no marks, so it cannot look nearly done.
export const STEPS = ['Statement in Lean', 'Proof without gaps', 'Replayed by the Lean kernel', 'Statement read by a person'];
export function trustSteps(p) {
  const level = p.check?.level, checked = level === 'kernel-checked';
  return [Boolean(level || p.module), checked || level === 'unfinished', checked, Boolean(p.review)];
}
export function trustWords(p) {
  const [stated, , checked, read] = trustSteps(p);
  if (checked) return read ? 'Checked by Lean, and read by a person' : 'Checked by Lean, not by a person';
  if (p.check?.level === 'unfinished') return 'Proof written, kernel replay not finished';
  if (p.check?.level === 'stale') return 'Files changed, to be checked again';
  if (p.check && p.check.level !== 'has-sorry') return 'The check did not accept the proof';
  return stated ? 'Statement in Lean, proof not finished' : 'Not started here';
}

// The groups of the menu, each with its items [href, title, state, card]. Titles, groups and order are plain data from
// lean/themes.json. A state is { id, steps, text }, from counts() in build-pages.mjs.
export function menuGroups() {
  const { groups } = site.themes;
  const out = groups.map((g) => ({ ...g, items: [] }));
  const put = (id, href, title) => {
    const t = site.themes.problems[id];
    const g = out.find((x) => x.id === t?.group);
    if (!g) throw new Error(`${id}: no group in lean/themes.json (known groups: ${groups.map((x) => x.id).join(', ')})`);
    const at = g.order?.indexOf(id) ?? -1;
    g.items.push({ at: at < 0 ? Infinity : at, item: [href, title, site.counts?.[id] ?? { id: 'new', steps: null, text: 'Not started here' }, t.card] });
  };
  for (const p of site.problems) put(p.id, `/p/${p.id}/`, p.title);
  for (const p of site.programme.problems) put(p.id, `/millennium/${p.id}/`, p.title);
  for (const p of site.landmarks?.problems ?? []) put(p.id, `/known/${p.id}/`, p.title);
  return out.filter((g) => g.items.length).map((g) => ({ ...g, items: g.items.sort((a, b) => (a.at === b.at ? 0 : a.at - b.at)).map((x) => x.item) }));
}
// What a group's heading says without opening it.
export function groupCount(g) {
  const own = g.items.filter(([, , s]) => s.steps);
  return own.length ? `${own.filter(([, , s]) => s.steps[2]).length} of ${own.length} checked` : 'none proved here';
}

// The marks are for the eye; the words beside them say the same.
const marks = (s) => `<span class="ms m-${s.id}">${s.steps ? `<span class="mk" aria-hidden="true">${s.steps.map((x) => (x ? '<i class="on"></i>' : '<i></i>')).join('')}</span>` : ''}${esc(s.text)}</span>`;

// One theorem in a list of names: in the menu, and on /problems/, from where site.js takes the lists of the other groups.
const at = (href, current) => (href === current ? ' aria-current="page"' : '');
export const groupItem = ([href, title, state, card], current) => `<li><a href="${href}"${at(href, current)}><span class="mn">${esc(title)}</span> <span class="mc">${esc(card)}</span> ${marks(state)}</a></li>`;

// A page carries only the names of the group it is in. Every other group is a link to its list on /problems/, so a page does
// not grow with the theorems of other groups (openspec/changes/human-needed, "A menu that does not grow"). A script opens them in place.
export function menu(current) {
  const link = (href, label) => `<li><a href="${href}"${at(href, current)}>${esc(label)}</a></li>`;
  const name = (g) => `${esc(g.title)} <span class="gn">${groupCount(g)}</span>`;
  const groups = menuGroups().map((g) => (g.items.some(([h]) => h === current)
    ? `<li><details class="grp" open><summary>${name(g)}</summary>\n<ul>${g.items.map((x) => groupItem(x, current)).join('')}</ul></details></li>`
    : `<li><a class="grp" href="/problems/#${g.id}">${name(g)}</a></li>`)).join('\n');
  // Workbenches: sections of their own pages, not of problems (lean/fermat-margin.json). Shown when this build makes them.
  const benches = WORKBENCHES.map((file) => JSON.parse(read(file))).filter((w) => site.pages?.includes(w.pages[0].href))
    .map((w) => `<li><details class="grp bench"${w.pages.some((p) => p.href === current) ? ' open' : ''}><summary>${esc(w.title)} <span class="gn">${esc(w.card)}</span></summary>
<ul>${w.pages.map((p) => `<li><a href="${p.href}"${at(p.href, current)}>${esc(p.title)}</a></li>`).join('')}</ul></details></li>`).join('\n');
  const { steps = [0, 0, 0, 0], of = 0 } = site.counts?.total ?? {};
  // Every step after the first is counted among the statements that are in Lean here.
  const outOf = (i) => (i ? steps[0] : of);
  // `human` is reviewCount() of site-review.mjs: what waits is a statement with a checked proof that nobody has read.
  const human = () => {
    const { read: done, of: all } = site.human, below = current !== HUMAN && current.startsWith(HUMAN);
    return `<li class="ask"><a href="${HUMAN}"${below ? ' aria-current="true"' : at(HUMAN, current)}>Human Needed <span class="gn">${done < all ? `${all - done} waiting for a reader` : `all ${all} read`}</span></a></li>`;
  };
  return `<details class="menu" id="menu"><summary aria-label="Menu"><span class="burger" aria-hidden="true"></span><span>Menu</span></summary>
<nav aria-label="Site"><ul>
${link('/', 'Home')}
${EXTRA.filter(([h]) => site.pages?.includes(h)).map(([h, l]) => (h === HUMAN ? human() : link(h, l))).join('\n')}
${(site.questions ?? []).map(([h, l]) => link(h, l)).join('\n')}
<li class="way"><p>How far to trust ${of} known theorems</p><ol>${STEPS.map((s, i) => `<li${steps[i] ? '' : ' class="none"'}><span>${s}</span> <b>${steps[i]} of ${outOf(i)}</b><span class="mb" aria-hidden="true"><i style="flex:${steps[i]}"></i><span style="flex:${outOf(i) - steps[i]}"></span></span></li>`).join('')}</ol></li>
<li class="find" hidden><label for="find">Find a theorem</label><input id="find" type="search" autocomplete="off"><span role="status"></span></li>
${groups}
${benches}
${link('/progress/', 'Progress')}
${link('/board/', 'Live board')}
</ul></nav></details>`;
}

// Where a statement on this site comes from. The same three words, everywhere, so that a reader never has to guess.
export const ORIGIN = {
  known: { label: 'Known', text: 'Published elsewhere, by others. Follow the link to check it.' },
  here: { label: 'Formalised here', text: 'A known theorem. The Lean proof was written in this project.' },
  measured: { label: 'Measured here', text: 'A number from our own runs. Nobody else has repeated it.' },
};
export const origin = (id) => `<span class="origin o-${id}" title="${esc(ORIGIN[id].text)}">${esc(ORIGIN[id].label)}</span>`;

// `assets`: more files for one page, such as ['/findings.css', '/graph.js'].
// A page with a painting names its licence in the footer: lean/art/LICENCE.md. Computed drawings are not meant.
const PAINTED = 'Painted pictures: made with AI on our own computers, <a rel="license" href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a>.';
export function withLicence(body) {
  if (!body.includes('<img src="/art/')) return body;
  return body.includes('</p></footer>') ? body.replace('</p></footer>', ` ${PAINTED}</p></footer>`) : `${body}\n<footer><p>${PAINTED}</p></footer>`;
}

export function shell({ title, description, body, current = '', style = '', themed = false, assets = [] }) {
  return `<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title><meta name="description" content="${esc(description)}">
<meta name="color-scheme" content="light dark"><link rel="icon" type="image/svg+xml" href="/favicon.svg"><link rel="alternate icon" type="image/png" href="/favicon.png"><link rel="apple-touch-icon" href="/apple-touch-icon.png"><link rel="stylesheet" href="/site.css"><script defer src="/site.js"></script>${assets.map((a) => (a.endsWith('.css') ? `<link rel="stylesheet" href="${a}">` : `<script defer src="${a}"></script>`)).join('')}</head>
<body${themed ? ` class="themed" style="${esc(style)}"` : ''}><a class="skip" href="#main">Skip to the content</a>
<header class="top">${menu(current)}<a class="brand" href="/">Lean progress board</a></header>
${withLicence(body)}
</body></html>
`;
}
