// The page /graph/. Everything is on the page already: this shows one map at a time and the chosen box beside it.
// The address names the chosen box (#mertens-third.logCorr), so links and the back button work by themselves.
(() => {
  const main = document.querySelector('main.graph');
  if (!main) return;
  const $ = (s, el = main) => el.querySelector(s), $$ = (s, el = main) => [...el.querySelectorAll(s)];
  const over = $('#overview'), walk = $('#walk'), panel = $('.gpanel'), bar = $('.gbar'), maps = $$('.gmap');
  let map = null, chosen = null, gap = null; // gap marks the place that the chosen article came from
  main.classList.add('live');
  bar.hidden = false;

  const boxes = (el) => $$('.n', el).filter((a) => a.getClientRects().length); // of the drawing on show
  const has = (m, id) => $$('.gtree a', m).some((a) => a.getAttribute('href') === `#${id}`) || $$('.n', m).some((a) => a.dataset.n === id);

  function choose(id) {
    const el = id ? document.getElementById(id) : null;
    const art = el?.classList.contains('gnode') ? el : null;
    if (el && !art && el.id !== 'overview' && map) return; // a link to the notes below
    if (chosen && chosen !== art) { gap.replaceWith(chosen); chosen = null; }
    const was = document.activeElement, first = map === null;
    over.hidden = !!art; walk.hidden = !art; panel.hidden = !art;
    main.classList.toggle('walking', !!art);
    if (!art) {
      const from = map;
      map = null;
      document.title = document.title.replace(/^.* · What/, 'What');
      if (id === 'overview' && from) { // back at the theorem one came from
        const a = boxes(over).find((x) => x.dataset.n === from.dataset.map);
        a?.focus({ preventScroll: true }); a?.scrollIntoView({ block: 'center' });
      }
      return;
    }
    // A theorem opens its own map. Any other box stays in the map on show, if that has it.
    const own = maps.find((m) => m.dataset.map === id) ?? (map && has(map, id) ? map : maps.find((m) => id.startsWith(`${m.dataset.map}.`)) ?? maps.find((m) => has(m, id)));
    const moved = own !== map;
    map = own;
    for (const m of maps) m.hidden = m !== map;
    if (chosen !== art) {
      gap = document.createComment(''); art.replaceWith(gap);
      panel.replaceChildren(art); panel.scrollTop = 0; chosen = art;
    }
    document.title = `${$('h3', art).textContent} · What rests on what · Lean progress board`;
    const near = new Set($$('li a[href^="#"]', art).map((a) => decodeURIComponent(a.getAttribute('href').slice(1)))); // all it names, also where no line is drawn
    for (const svg of $$('.gsvg', map)) {
      svg.classList.add('picked');
      for (const e of $$('.e', svg)) {
        const hot = e.dataset.a === id || e.dataset.b === id;
        e.classList.toggle('hot', hot);
        if (hot) e.parentNode.insertBefore(e, $('.n', e.parentNode)); // on top of the pale lines
      }
      for (const a of $$('.n', svg)) {
        const on = a.dataset.n === id;
        a.classList.toggle('on', on);
        a.classList.toggle('near', !on && near.has(a.dataset.n));
        if (on) a.setAttribute('aria-current', 'true'); else a.removeAttribute('aria-current');
      }
    }
    const box = map.contains(was) && was.dataset?.n === id ? was : boxes(map).find((a) => a.dataset.n === id);
    if (was !== box) (box ?? $('h3', art)).focus({ preventScroll: true });
    if (moved || first) scrollTo({ top: walk.getBoundingClientRect().top + scrollY - 60, behavior: 'instant' });
    if (box) show(box);
  }

  // Keeps a box in view: above the sheet on a phone, and inside a map that is wider than the screen.
  function show(box) {
    const r = box.getBoundingClientRect(), low = panel.getBoundingClientRect();
    const floor = low.width > innerWidth - 40 ? Math.min(innerHeight * 0.6, low.top) : innerHeight;
    const by = r.top < 70 ? r.top - 90 : r.bottom > floor - 10 ? r.bottom - floor + 30 : 0;
    if (by) scrollBy({ top: by, behavior: 'instant' }); // the page scrolls smoothly otherwise, and the next measure would be wrong
    const s = box.closest('.gscroll'), q = s.getBoundingClientRect();
    if (r.left < q.left) s.scrollLeft += r.left - q.left - 12; else if (r.right > q.right) s.scrollLeft += r.right - q.right + 12;
  }

  // Arrow keys go to the nearest box in that direction.
  main.addEventListener('keydown', (e) => {
    const dir = { ArrowUp: [0, -1], ArrowDown: [0, 1], ArrowLeft: [-1, 0], ArrowRight: [1, 0] }[e.key];
    const from = e.target.closest?.('.n');
    if (!dir || !from || e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    e.preventDefault();
    const mid = (a) => { const r = a.getBoundingClientRect(); return [r.left + r.width / 2, r.top + r.height / 2]; };
    const [x, y] = mid(from);
    let best = null, least = Infinity;
    for (const a of boxes(from.closest('.gsvg'))) {
      const [p, q] = mid(a), along = (p - x) * dir[0] + (q - y) * dir[1], aside = Math.abs((p - x) * dir[1]) + Math.abs((q - y) * dir[0]);
      if (a === from || along < 12 || (dir[0] && aside > along)) continue; // left and right stay near the row
      const far = along + aside * 0.45;
      if (far < least) { least = far; best = a; }
    }
    if (best) { best.focus({ preventScroll: true }); show(best); }
  });
  addEventListener('keydown', (e) => { if (e.key === 'Escape' && map && !document.getElementById('menu')?.open) location.hash = 'overview'; });

  const read = () => { let id = ''; try { id = decodeURIComponent(location.hash.slice(1)); } catch { /* not a name */ } choose(id); };
  addEventListener('hashchange', read);
  read();
})();
