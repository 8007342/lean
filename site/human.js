// Human Needed (scripts/site-review.mjs). Everything can be read and sent without this file. It sends nothing: the choices go into
// the address of a link and into a text. They are kept in this tab only (sessionStorage).
(() => {
  // An old address /review/#<id> arrives on the landing page as #<id>.
  const moveOn = () => {
    const row = document.getElementById(location.hash.slice(1));
    if (row && row.matches('main li[id]')) location.replace(row.querySelector('a').href);
  };
  addEventListener('hashchange', moveOn);
  moveOn();

  // KEY: the answers. SAME: those about shared definitions, { <fingerprint>: [answer, line, title, id] }.
  const $ = (id) => document.getElementById(id), KEY = 'human-needed', SAME = `${KEY}-same`, MOVED = `${KEY}-moved`;
  // The browser may refuse to keep anything. Then the pages work without it.
  const attempt = (f) => { try { return f(); } catch { return null; } };
  const read = (k) => attempt(() => JSON.parse(sessionStorage.getItem(k)));
  const put = (k, v) => attempt(() => { sessionStorage.setItem(k, JSON.stringify(v)); return true; });
  const drop = (k) => attempt(() => sessionStorage.removeItem(k));
  const keep = (key, more) => { const all = read(KEY); return put(KEY, { ...all, [key]: { ...all?.[key], ...more } }); };
  const each = (what, f) => document.querySelectorAll(what).forEach(f);
  const serve = () => { each('main [data-js]', (e) => { e.hidden = false; }); each('main [data-nojs]', (e) => { e.hidden = true; }); };

  if ($('thanks')) {
    put(KEY, {}); // {} is "cleared"; no entry is "never kept"
    if (read(SAME)) serve();
    $('forget')?.addEventListener('click', () => { drop(SAME); $('forgotten').textContent = 'Forgotten.'; });
  }
  // After an answer the next page begins at its heading.
  if (read(MOVED)) { drop(MOVED); $('question')?.focus({ preventScroll: true }); }

  // A card: { <its number>: [answer, line, title and id it was kept from] }
  const card = $('card');
  if (card) {
    const { key, n, next, same, id, title } = card.dataset, line = $('line'), said = $('said'), offer = $('offer');
    if (!keep(key)) return;
    const now = () => read(KEY)?.[key]?.[n] ?? ['', ''];
    const old = () => { const o = same && read(SAME)?.[same]; return o && o[3] !== id ? o : null; };
    const goOn = (entry) => { keep(key, { [n]: entry }); put(MOVED, 1); location.assign(next); };
    const show = () => {
      const [a, words, from] = now(), o = !a && !words && old();
      line.value = words;
      if (offer) offer.hidden = !o;
      if (o) $('offered').textContent = `You answered this in “${o[2]}”: ${o[0]}.${o[1].trim() && ` You wrote: “${o[1].trim()}”`} Keep it?`;
      said.hidden = !a;
      said.textContent = a && `Your answer so far: ${a}${from ? `, kept from “${from}”` : ''}. You can change it or press it again to go on.`;
    };
    line.addEventListener('input', () => { const [a, , ...from] = now(); keep(key, { [n]: [a, line.value, ...from] }); });
    card.addEventListener('click', ({ target }) => {
      if (!target.value || target === line) return;
      if (same) put(SAME, { ...read(SAME), [same]: [target.value, line.value, title, id] });
      goOn([target.value, line.value]);
    });
    offer?.addEventListener('click', ({ target: { value } }) => {
      if (value === 'keep') goOn(old());
      if (value === 'again') { offer.hidden = true; $('question').focus(); }
    });
    addEventListener('pageshow', show);
    show();
    serve();
  }

  // The end of the cards.
  const link = $('github'), take = $('take'), more = $('more'), cut = $('cut'), copy = $('copy'), copied = $('copied');
  if (!link) return;
  const LIMIT = 4000; // characters of the whole address
  const address = link.href, text = take.textContent, { key } = $('answers').dataset;
  const given = (n) => read(KEY)?.[key]?.[n] ?? [];
  const fill = (s) => { let n = 0; return s.replace(/Yes \/ no \/ not sure: ?/g, (blank) => { const [a, , , from] = given(++n); return a ? `Answer: ${a}${from ? ` (kept from ${from})` : ''}` : blank; }); };

  const write = () => {
    const lines = [];
    each('#answers [data-n]', (e) => {
      const { n } = e.dataset, [a, words, from] = given(n), said = words?.trim();
      if (said) lines.push(`Question ${n}: ${said}`);
      e.textContent = (a || 'No answer yet') + (from ? `, kept from “${from}”` : '') + (said ? `. ${said}` : '');
    });
    const note = [...lines, more.value.trim()].filter(Boolean).join('\n'), url = new URL(address), q = url.searchParams;
    q.set('answers', fill(q.get('answers')));
    const chars = Array.from(note), fits = (n) => { q.set('remarks', chars.slice(0, n).join('') + (n < chars.length ? ' […]' : '')); return url.href.length <= LIMIT; };
    const short = !!note && !fits(chars.length);
    if (short) {
      let lo = 0, hi = chars.length; // the longest beginning that fits
      while (hi - lo > 1) { const mid = (lo + hi) >> 1; if (fits(mid)) lo = mid; else hi = mid; }
      fits(lo);
    }
    link.href = url.href;
    take.textContent = fill(text).replace('Anything else:\n', (s) => (note ? `${s}${note}\n` : s));
    if (cut.hidden === short) {
      cut.hidden = !short;
      cut.textContent = short ? 'Your text is too long for the link, so GitHub gets only the beginning of it. All of it is in the text to copy, under “No GitHub account?”.' : '';
    }
    if (copied.textContent) copied.textContent = ''; // it is about an older text now
  };

  serve();
  const restore = () => { const all = read(KEY); if (all) more.value = all[key]?.note ?? ''; write(); };
  $('answers').addEventListener('input', () => { write(); keep(key, { note: more.value }); });
  addEventListener('pageshow', restore); // a browser may bring old choices back
  restore();
  copy.addEventListener('click', async () => {
    copied.textContent = ''; // so that a second copy is announced too
    try { await navigator.clipboard.writeText(take.textContent); copied.textContent = 'Copied'; } catch { copied.textContent = 'Please select the text and copy it'; }
  });
})();
