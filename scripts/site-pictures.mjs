// /pictures/: the gallery of the pictures and films that were painted in sets. The list is lean/art/choices.json, with the choice of the
// operator; lean/art/tools/show.mjs puts the files there. Films also go on the page of their theorem.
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

export function picturesPage(problems, shell) {
  const all = JSON.parse(readFileSync(join(ROOT, 'lean/art/choices.json'), 'utf8')), list = all.filter((c) => c.chosen), open = all.filter((c) => !c.chosen && !c.closed);
  const programme = JSON.parse(readFileSync(join(ROOT, 'lean/programme.json'), 'utf8')).problems;
  const names = { journey: 'The garden', millennium: 'The seven Millennium problems' };
  // pages that are not a proof: no step; `at` is the place of a scene
  const special = { centilean: { title: 'CentiLEAN', href: '/centilean/', at: '#next' }, graph: { title: 'What rests on what', href: '/graph/' } };
  const spot = (c, sp) => `${sp.href}${scene(c) ? sp.at ?? '' : ''}`;
  const landmark = (c) => c.theme === 'millennium' && c.place !== 'hero', scene = (c) => c.place.startsWith('scene');
  const films = problems.filter((p) => film(p.id));
  const entry = (c) => {
    const [key, p] = Object.entries(pictures()).find(([, x]) => x.n === c.n) ?? [];
    if (!p) throw new Error(`lean/art/choices.json: number ${c.n} is not on the site; run lean/art/tools/show.mjs`);
    const of = problems.find((x) => x.id === c.theme), mill = landmark(c) && programme.find((x) => x.id === c.place);
    const sp = special[c.theme], name = mill?.title ?? of?.title ?? sp?.title ?? names[c.theme];
    if (!name) throw new Error(`lean/art/choices.json: ${c.theme} has no title`);
    const href = mill ? `/millennium/${mill.id}/` : of ? `/p/${of.id}/${scene(c) ? `#proof-${c.step}` : ''}` : sp ? spot(c, sp) : '';
    const label = `${c.n}. ${esc(name)}${c.step ? `, step ${c.step}` : ''}`;
    return `<figure class="pick" id="n${c.n}"><img src="/art/${key}-${scene(c) ? 600 : 800}.webp" width="800" height="500" alt="${esc(c.alt)}" loading="lazy"><figcaption>${href ? `<a href="${href}">${label}</a>` : label}</figcaption></figure>`;
  };
  const waiting = (c) => {
    const p = problems.find((x) => x.id === c.theme), sp = special[c.theme], name = p?.title ?? sp?.title ?? names[c.theme];
    if (!name) throw new Error(`lean/art/choices.json: ${c.theme} has no title`);
    return `<section class="pick" id="n${c.n}"><h3>${c.n}. ${p ? `<a href="/p/${p.id}/${scene(c) ? `#proof-${c.step}` : ''}">${esc(name)}</a>` : sp ? `<a href="${spot(c, sp)}">${esc(name)}</a>` : esc(name)}${c.step ? `, step ${c.step}` : sp && scene(c) ? '' : ', top of the page'}</h3>${c.caption ? `<p>${esc(c.caption)}</p>` : ''}
<div class="pair">${c.candidates.map((n) => `<figure><img src="/art/choose/${c.n}-${n}.webp" width="800" height="500" alt="${n === c.recommended ? esc(c.alt) : `Another painting of the same scene as ${c.n}${'AB'[c.recommended - 1]}.`}" loading="lazy"><figcaption><b>${c.n}${'AB'[n - 1]}</b>${n === c.recommended ? ' · our suggestion' : ''}</figcaption></figure>`).join('')}</div></section>`;
  };
  const part = (id, head, text, test) => `<h2 id="${id}">${head}</h2><p>${text}</p>\n<div class="pair">${list.filter(test).map(entry).join('\n')}</div>`;
  return shell({
    title: 'Pictures and films · Lean progress board', current: PICTURES, assets: FILM_ASSETS,
    description: 'The painted pictures and the films of the Lean progress board, each with a link to its page.',
    body: `<main id="main"><h1>Pictures and films</h1>
<p class="lead">Every picture belongs to one theorem or one question. The link under it leads there.</p>
<p>A program placed the parts that carry the mathematics, and an image model painted the rest. A picture helps you to imagine a claim. It proves nothing.</p>
<nav class="onpage" aria-label="On this page">${open.length ? '<a href="#waiting">Waiting for a choice</a>' : ''}<a href="#films">Films</a><a href="#landmarks">The seven Millennium problems</a><a href="#top-pictures">Theorems</a><a href="#inside">Pictures inside a proof</a><a href="#garden">The garden</a></nav>
${open.length ? `<h2 id="waiting">Waiting for a choice</h2><p>These pictures are new. They are not on their pages yet. Where there are two, A and B show the same scene, painted twice.</p>\n${open.map(waiting).join('\n')}\n` : ''}<h2 id="films">Films</h2><p>A film starts only when you press play. The buttons below it go one jump forward or back.</p>
${films.map((p) => `<section><h3><a href="/p/${p.id}/">${esc(p.title)}</a></h3>${film(p.id)}</section>`).join('\n')}
${part('landmarks', 'The seven Millennium problems', 'These are pictures of the questions, not of answers.', landmark)}
${part('top-pictures', 'Theorems', 'Each of these stands at the top of its page.', (c) => c.place === 'hero' && !names[c.theme])}
${part('inside', 'Pictures inside a proof', 'Each of these stands at one step of a proof.', scene)}
${part('garden', 'The garden', 'These are for a walk through all theorems that is not built yet.', (c) => names[c.theme] && !landmark(c))}
</main><footer><p>Part of the <a href="/">Lean progress board</a>.</p></footer>`,
  });
}
