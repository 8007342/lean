// Comfort only. Without this file the menu opens too (a <details> element), and each group of it leads to its list on /problems/.
(() => {
  const menu = document.getElementById('menu');
  if (!menu) return;
  const close = () => { if (menu.open) { menu.open = false; menu.querySelector('summary').focus(); } };
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') close(); });
  document.addEventListener('click', (e) => { if (menu.open && !menu.contains(e.target)) menu.open = false; });
  // Show where the reader is, in the sidebar and when the menu opens.
  const nav = menu.querySelector('nav'), here = nav.querySelector('.grp [aria-current]');
  const showHere = () => { if (here) nav.scrollTop += here.getBoundingClientRect().top - nav.getBoundingClientRect().top - nav.clientHeight / 3; };
  menu.addEventListener('toggle', () => { if (menu.open) showHere(); });
  showHere();

  // The filter: every word must occur in the title, the line below it, its state or the name of its group.
  const box = nav.querySelector('.find'), input = box.querySelector('input'), said = box.querySelector('[role=status]');
  const plain = (s) => s.normalize('NFD').replace(/\p{M}/gu, '').toLowerCase().replace(/[^\p{L}\p{N}]+/gu, ' ').trim();
  // A page has only the names of its own group. The others become groups that open here, and get their names from /problems/, once.
  // Until then, and if that fails, such a group holds its link.
  const far = [...nav.querySelectorAll('a.grp')].map((a) => {
    const d = document.createElement('details'), s = document.createElement('summary'), ul = document.createElement('ul'), li = document.createElement('li'), id = a.hash.slice(1);
    d.className = 'grp';
    a.replaceWith(d);
    s.append(...a.childNodes);
    a.className = ''; a.append('Open the list'); li.append(a); ul.append(li); d.append(s, ul);
    d.addEventListener('toggle', () => { if (d.open) load().catch(() => {}); });
    return { id, ul };
  });
  let list;
  const load = () => list ??= fetch('/problems/').then((r) => (r.ok ? r.text() : Promise.reject())).then((html) => {
    const page = new DOMParser().parseFromString(html, 'text/html'), names = far.map((g) => page.getElementById(g.id).querySelectorAll('li'));
    far.forEach((g, i) => g.ul.replaceChildren(...names[i]));
  }).catch((e) => { list = null; throw e; });
  nav.addEventListener('focusin', () => load().catch(() => {}), { once: true });
  const groups = [...nav.querySelectorAll('.grp')].map((d) => ({ d, name: d.querySelector('summary').firstChild.data }));
  let before = null; // which groups were open when the reader began to type
  box.hidden = false;
  input.addEventListener('input', async () => {
    try { await load(); } catch { said.textContent = 'The list did not load. Try again, or open a group below.'; return; }
    const words = plain(input.value).split(' ').filter(Boolean);
    if (words.length && !before) before = groups.map((g) => g.d.open);
    let n = 0;
    groups.forEach((g, i) => {
      let k = 0;
      for (const li of g.d.querySelectorAll('li')) {
        const text = plain(`${g.name} ${li.textContent}`);
        li.hidden = !words.every((w) => text.includes(w));
        if (!li.hidden) k++;
      }
      n += k;
      g.d.hidden = !k;
      if (words.length) g.d.open = true; else if (before) g.d.open = before[i];
    });
    if (!words.length) before = null;
    said.textContent = words.length ? `${n} found` : '';
  });
})();

// Proof pages (plan/proofreading-ux.md). Links, code blocks and previews work without this; it adds pinning and comfort.
(() => {
  const $ = (s) => document.querySelector(s);
  const openAt = (hash) => {
    let el;
    try { el = document.getElementById(decodeURIComponent(hash.slice(1))); } catch { return; }
    if (!el) return;
    let shut = false;
    for (let d = el.closest('details'); d; d = d.parentElement.closest('details')) if (!d.open) d.open = shut = true;
    if (shut) el.scrollIntoView();
  };
  addEventListener('hashchange', () => openAt(location.hash));
  openAt(location.hash);
  if (!HTMLElement.prototype.showPopover) return hideLean();

  const from = new WeakMap(); // the button that last opened each preview
  const pins = new Map(); // preview -> its entry in the side panel
  const isOpen = (pv) => pv.matches(':popover-open');
  const make = (tag, props = {}, ...kids) => { const e = Object.assign(document.createElement(tag), props); e.append(...kids); return e; };

  // The side panel. Each entry is a <details>, so any number can be open, and a reader can go back and forth.
  const count = make('span');
  const list = make('div', { className: 'pinlist' });
  const fold = make('button', { type: 'button', className: 'btn', id: 'fold' }); // for the sheet on a phone
  const clear = make('button', { type: 'button', className: 'btn', textContent: 'Unpin all' });
  const panel = make('aside', { id: 'pins', hidden: true }, make('div', { className: 'pinhead' }, count, fold, clear), list);
  // The left edge of the panel: drag it, or use the arrow keys. CSS keeps the width within limits.
  const grip = make('div', { className: 'grip', tabIndex: 0 });
  const wide = () => Math.round(panel.getBoundingClientRect().width);
  const widen = (px) => {
    if (px) document.documentElement.style.setProperty('--pinw', `${px}px`);
    grip.setAttribute('aria-valuenow', Math.round(wide() / innerWidth * 100));
  };
  for (const [k, v] of Object.entries({ role: 'separator', 'aria-orientation': 'vertical', 'aria-label': 'Width of the pinned definitions, in percent of the window', 'aria-valuemin': 0, 'aria-valuemax': 100 })) grip.setAttribute(k, v);
  grip.addEventListener('pointerdown', (e) => { e.preventDefault(); grip.setPointerCapture(e.pointerId); });
  grip.addEventListener('pointermove', (e) => { if (grip.hasPointerCapture(e.pointerId)) widen(document.documentElement.clientWidth - e.clientX); });
  grip.addEventListener('keydown', (e) => {
    const by = { ArrowLeft: 32, ArrowRight: -32 }[e.key];
    if (by) { e.preventDefault(); widen(wide() + by); }
  });
  panel.prepend(grip);
  panel.setAttribute('aria-label', 'Pinned definitions');
  count.setAttribute('role', 'status');
  document.body.append(panel);
  const folded = (yes) => { list.hidden = yes; fold.textContent = yes ? 'Show' : 'Hide'; fold.setAttribute('aria-expanded', !yes); };
  folded(false);
  const update = () => { panel.hidden = !pins.size; count.textContent = `${pins.size} pinned`; clear.hidden = pins.size < 2; widen(); };
  // The text gets narrower when the panel opens. Keep the phrase where the reader sees it.
  const still = (el, change) => {
    const top = el?.getBoundingClientRect().top;
    change();
    if (el?.isConnected) scrollBy({ top: el.getBoundingClientRect().top - top, behavior: 'instant' });
  };

  // The content moves into the panel, so nothing is on the page twice.
  const pin = (pv) => {
    const [bar, head, ...rest] = pv.children;
    const title = make('span', { className: 'pintitle' });
    title.append(...[...head.childNodes].map((n) => n.cloneNode(true)));
    const kind = make('span', { className: 'small', textContent: bar.querySelector('.small').textContent });
    const off = make('button', { type: 'button', className: 'btn', textContent: 'Unpin' });
    const entry = make('details', { open: true }, make('summary', {}, title, ' ', kind), ...rest, off);
    off.addEventListener('click', () => { unpin(pv); (list.querySelector('summary') ?? from.get(pv))?.focus({ preventScroll: true }); });
    for (const e of pins.values()) e.open = false; // the new one is open, the others wait folded
    pins.set(pv, entry);
    list.prepend(entry);
    if (isOpen(pv)) pv.hidePopover();
    folded(false); still(from.get(pv), update);
    entry.querySelector('summary').focus({ preventScroll: true });
  };
  const unpin = (pv) => {
    const entry = pins.get(pv);
    pv.append(...[...entry.children].slice(1, -1));
    entry.remove(); pins.delete(pv); update();
  };
  const show = (pv) => { // the phrase of a pinned preview leads to its entry
    const entry = pins.get(pv);
    folded(false); entry.open = true;
    entry.scrollIntoView({ block: 'nearest' });
    entry.querySelector('summary').focus({ preventScroll: true });
  };
  fold.addEventListener('click', () => folded(!list.hidden));
  clear.addEventListener('click', () => { for (const pv of [...pins.keys()]) unpin(pv); });
  addEventListener('beforeprint', () => { for (const pv of [...pins.keys()]) unpin(pv); }); // print lists every preview
  for (const b of document.querySelectorAll('.pin')) b.hidden = false;

  document.addEventListener('click', (e) => {
    const ref = e.target.closest('.ref'), pinner = e.target.closest('.pin'), link = e.target.closest('a[href^="#"]');
    if (ref) {
      const pv = document.getElementById(ref.getAttribute('popovertarget'));
      if (pins.has(pv)) { e.preventDefault(); show(pv); } else from.set(pv, ref);
    }
    if (pinner) pin(pinner.closest('.pv'));
    if (link) {
      for (const pv of document.querySelectorAll('.pv:popover-open')) pv.hidePopover();
      openAt(link.getAttribute('href'));
    }
  });
  document.addEventListener('toggle', (e) => { // does not bubble, so it is caught on the way down
    const pv = e.target;
    if (!pv.classList?.contains('pv') || !isOpen(pv)) return;
    // A sheet at the bottom must not cover the phrase it belongs to.
    const b = from.get(pv), box = pv.getBoundingClientRect();
    if (!b || b.closest('.pv, #pins') || box.width < innerWidth - 40) return;
    const over = b.getBoundingClientRect().bottom + 12 - box.top;
    if (over > 0) scrollBy(0, over);
  }, true);
  hideLean();

  function hideLean() {
    const b = $('#hide-lean');
    if (!b) return;
    b.hidden = false;
    b.addEventListener('click', () => {
      const show = b.textContent.startsWith('Show');
      for (const d of document.querySelectorAll('#proof .decl')) d.open = show;
      b.textContent = `${show ? 'Hide' : 'Show'} the Lean statements`;
    });
  }
})();
