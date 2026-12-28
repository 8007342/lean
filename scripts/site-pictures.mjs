// /pictures/: the new pictures and films, side by side, so that the operator can judge them on the live site. The list is
// lean/art/choices.json; the files are put there by lean/art/tools/show.mjs. Films also go on the page of their theorem.
import { existsSync, readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { esc, pictures } from './site-lib.mjs';

const ROOT = join(dirname(fileURLToPath(import.meta.url)), '..');
export const PICTURES = '/pictures/';
export const FILM_ASSETS = ['/pictures.css', '/film.js'];

// The figure that lean/art/tools/film_encode.py wrote, with the addresses of the site. No film: ''.
export function film(id) {
  const file = join(ROOT, `lean/art/${id}/film/figure.html`);
  if (!existsSync(file)) return '';
  const figure = /<figure class="film"[\s\S]*?<\/figure>/.exec(readFileSync(file, 'utf8'))?.[0];
  if (!figure) throw new Error(`${file}: no figure`);
  return figure.replaceAll('src="film-', `src="/films/${id}/film-`).replace('poster="', `poster="/films/${id}/`).replaceAll('"film-text"', `"film-text-${id}"`);
}

const PLACE = { hero: 'top of the page', scene: 'inside the proof', station: 'way through the garden', landmark: 'one of the seven problems' };
export function picturesPage(problems, shell) {
  const list = JSON.parse(readFileSync(join(ROOT, 'lean/art/choices.json'), 'utf8'));
  const names = { journey: 'The garden', millennium: 'The Millennium problems' };
  const programme = JSON.parse(readFileSync(join(ROOT, 'lean/programme.json'), 'utf8')).problems;
  const landmark = (c) => c.theme === 'millennium' && c.place !== 'hero';
  const title = (c) => (landmark(c) ? programme.find((p) => p.id === c.place)?.title : problems.find((p) => p.id === c.theme)?.title ?? names[c.theme]);
  const kept = list.filter((c) => c.place === 'hero' && problems.some((p) => p.id === c.theme) && pictures()[c.theme] && !pictures()[c.theme].trial).map((c) => c.n);
  const films = problems.filter((p) => film(p.id));
  const img = (src, alt) => `<img src="${src}" width="800" height="500" alt="${esc(alt)}" loading="lazy">`;
  const entry = (c) => {
    const p = problems.find((x) => x.id === c.theme), name = title(c), now = pictures()[c.theme];
    if (!name) throw new Error(`lean/art/choices.json: ${c.theme} has no title`);
    const [kind, k] = landmark(c) ? ['landmark'] : c.place.split('-');
    const old = c.place === 'hero' && now && !now.trial ? `<figure>${img(`/art/${c.theme}-800.webp`, now.alt)}<figcaption>On the page now</figcaption></figure>` : '';
    return `<section class="pick" id="n${c.n}"><h3>${c.n}. ${p ? `<a href="/p/${p.id}/">${esc(name)}</a>` : esc(name)} <span class="small">${PLACE[kind]}${k ? `, picture ${k}` : ''}</span></h3>${landmark(c) && c.caption ? `<p>${esc(c.caption)}</p>` : ''}
<div class="pair">${old}${c.candidates.map((n) => `<figure>${img(`/art/choose/${c.n}-${n}.webp`, n === c.recommended ? c.alt : `Another painting of the same scene as ${c.n}${'AB'[c.recommended - 1]}.`)}<figcaption><b>${c.n}${'AB'[n - 1]}</b>${n === c.recommended ? ' · our suggestion' : ''}</figcaption></figure>`).join('')}</div></section>`;
  };
  const part = (id, head, text, test) => `<h2 id="${id}">${head}</h2><p>${text}</p>\n${list.filter(test).map(entry).join('\n')}`;
  return shell({
    title: 'New pictures and films · Lean progress board', current: PICTURES, assets: FILM_ASSETS,
    description: 'New pictures and films for the theorem pages, side by side, before we decide which ones stay.',
    body: `<main id="main"><h1>New pictures and films</h1>
<p class="lead">These pictures and films are on trial. Nothing here is decided yet.</p>
<p>Each picture has a number. Where there are two, A and B show the same scene, painted twice. A program placed the parts that carry the mathematics, and the painting fills in the rest.</p>
<nav class="onpage" aria-label="On this page"><a href="#films">Films</a><a href="#top-pictures">Pictures at the top of a page</a><a href="#inside">Pictures inside a proof</a><a href="#landmarks">The seven Millennium problems</a><a href="#garden">The garden</a></nav>
<h2 id="films">Films</h2><p>A film starts only when you press play. The buttons below it go one jump forward or back.</p>
${films.map((p) => `<section><h3><a href="/p/${p.id}/">${esc(p.title)}</a></h3>${film(p.id)}</section>`).join('\n')}
${part('top-pictures', 'Pictures at the top of a page', 'Our suggestion is already at the top of its theorem page, on trial. ' + `The numbers ${kept.join(', ').replace(/, (\d+)$/, ' and $1')} keep the picture they had, and it is shown here first.`, (c) => c.place === 'hero' && !names[c.theme])}
${part('inside', 'Pictures inside a proof', 'These are only on this page so far.', (c) => c.place.startsWith('scene'))}
${part('landmarks', 'The seven Millennium problems', 'These are for the pages of the seven problems. They are only on this page so far. They are pictures of the questions, not of answers.', landmark)}
${part('garden', 'The garden', 'These are for a walk through all theorems that is not built yet.', (c) => names[c.theme] && !landmark(c))}
</main><footer><p>Part of the <a href="/">Lean progress board</a>.</p></footer>`,
  });
}
