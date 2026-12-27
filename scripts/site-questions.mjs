// Pages that answer one question of a reader: /questions/<id>/. Words: lean/questions.json. Plan: plan/flows-and-p-np.md.
import { REPO, day, esc, read, shell } from './site-lib.mjs';

let words = null;
const questions = () => (words ??= JSON.parse(read('lean/questions.json')).pages);
const href = (q) => `/questions/${q.id}/`;
export const questionPages = () => questions().map(href);
export const questionMenu = () => questions().map((q) => [href(q), q.menu]);

/** Plain words, with **strong** and [words](address). An address is a page of this site or https. */
export const rich = (s) => esc(s).replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>').replace(/\[([^\]]+)\]\((\/[^)\s]*|https:[^)\s]+)\)/g, '<a href="$2">$1</a>');
const paras = (xs = []) => xs.map((x) => `<p>${rich(x)}</p>`).join('\n');
const list = (xs) => (xs ? `<ul>${xs.map((x) => `<li>${rich(x)}</li>`).join('\n')}</ul>` : '');
const table = (t) => (t ? `<div class="scroll"><table><thead><tr>${t.head.map((h) => `<th scope="col">${esc(h)}</th>`).join('')}</tr></thead>
<tbody>${t.rows.map((r) => `<tr>${r.map((c) => `<td>${rich(c)}</td>`).join('')}</tr>`).join('\n')}</tbody></table></div>` : '');

export function questionPage(q) {
  const body = `<main id="main">
<p class="kicker">A question</p><h1>${esc(q.title)}</h1>
<p class="lead">${rich(q.lead)}</p>
<nav class="onpage" aria-label="On this page">${q.sections.map((s) => `<a href="#${s.id}">${esc(s.title)}</a>`).join('')}</nav>
${q.sections.map((s) => [`<h2 id="${s.id}">${esc(s.title)}</h2>`, paras(s.text), list(s.list), table(s.table), paras(s.after)].filter(Boolean).join('\n')).join('\n')}
<h2 id="sources">Sources</h2>
<p class="small">Read on ${day(q.asOf)}. An AI (Claude) wrote this page. No person has confirmed it yet.</p>
<ul>${q.sources.map(([t, u, note]) => `<li><a href="${esc(u)}">${esc(t)}</a>. ${esc(note)}</li>`).join('\n')}</ul>
</main><footer><p>Part of the <a href="/">Lean progress board</a>. <a href="${REPO}">Source and history</a>.</p></footer>`;
  return shell({ title: `${q.title} · Lean progress board`, description: q.lead, current: href(q), body });
}
export const questionSection = () => questions().map((q) => [`site${href(q)}index.html`, questionPage(q)]);
