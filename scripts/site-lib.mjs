// Shared by the page generators: the page shell with its menu, themes, and the motifs.
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

export const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
export const REPO = 'https://github.com/8007342/lean';
export const read = (p) => readFileSync(join(ROOT, p), 'utf8');
export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
export const day = (iso) => new Date(iso).toLocaleDateString('en-GB', { day: 'numeric', month: 'long', year: 'numeric', timeZone: 'UTC' });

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
  return pic ? `<figure class="scene">${pic}</figure><div class="under">${text}</div>` : `<div class="hero"><div class="motif">${motif(t)}</div><div>\n${text}</div></div>`;
}
// The drawing, further down, for a page whose top is a picture.
export const drawing = (key, t) => (pictures()[key] ? `<figure class="drawing"><div class="motif">${motif(t)}</div><figcaption class="small">${esc(t.caption)}</figcaption></figure>` : '');

// Everything the menu lists. set() is called once, with the problems of this build.
let site = null;
export const set = (s) => { site = s; };
export const get = () => site;

// The entries of the menu: [group, [[href, title, count]]]. Titles and groups are plain data from lean/themes.json.
// A count is { done, of, text }: lemmas Lean has accepted, of those in the plan. It says nothing about difficulty.
export function menuGroups() {
  const { groups } = site.themes;
  const out = groups.map((g) => ({ ...g, items: [] }));
  const put = (id, href, title) => {
    const t = site.themes.problems[id];
    const g = out.find((x) => x.id === t?.group);
    if (!g) throw new Error(`${id}: no group in lean/themes.json (known groups: ${groups.map((x) => x.id).join(', ')})`);
    g.items.push([href, title, site.counts?.[id] ?? { done: 0, of: 0, text: 'No plan yet' }]);
  };
  for (const p of site.problems) put(p.id, `/p/${p.id}/`, p.title);
  for (const p of site.programme.problems) put(p.id, `/millennium/${p.id}/`, p.title);
  return out.filter((g) => g.items.length);
}

// The bar is for the eye; the words beside it say the same.
const meter = (c) => `<span class="mb" aria-hidden="true">${c.of ? `<i style="flex:${c.done}"></i><span style="flex:${c.of - c.done}"></span>` : ''}</span><span class="mt">${esc(c.text)}</span>`;

export function menu(current) {
  const link = (href, label, count) => `<a href="${href}"${href === current ? ' aria-current="page"' : ''}>${esc(label)}${count ? meter(count) : ''}</a>`;
  const total = site.counts?.total;
  const groups = menuGroups().map((g) => `<li><details class="grp"${g.items.some(([h]) => h === current) ? ' open' : ''}><summary>${esc(g.title)}</summary>
<ul>${g.items.map(([h, t, c]) => `<li>${link(h, t, c)}</li>`).join('')}</ul></details></li>`).join('\n');
  return `<details class="menu" id="menu"><summary aria-label="Menu"><span class="burger" aria-hidden="true"></span><span>Menu</span></summary>
<nav aria-label="Site"><ul>
<li>${link('/', 'Home')}</li>
${groups}
<li>${link('/progress/', 'Progress', total)}</li>
<li>${link('/centilean/', 'CentiLEAN')}</li>
<li>${link('/board/', 'Live board')}</li>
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
export function shell({ title, description, body, current = '', style = '', themed = false, assets = [] }) {
  return `<!DOCTYPE html>
<html lang="en"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title><meta name="description" content="${esc(description)}">
<meta name="color-scheme" content="light dark"><link rel="icon" type="image/svg+xml" href="/favicon.svg"><link rel="alternate icon" type="image/png" href="/favicon.png"><link rel="apple-touch-icon" href="/apple-touch-icon.png"><link rel="stylesheet" href="/site.css"><script defer src="/site.js"></script>${assets.map((a) => (a.endsWith('.css') ? `<link rel="stylesheet" href="${a}">` : `<script defer src="${a}"></script>`)).join('')}</head>
<body${themed ? ` class="themed" style="${esc(style)}"` : ''}><a class="skip" href="#main">Skip to the content</a>
<header class="top">${menu(current)}<a class="brand" href="/">Lean progress board</a></header>
${body}
</body></html>
`;
}
