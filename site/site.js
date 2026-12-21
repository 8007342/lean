// Comfort only. The menu and every group work without this file (they are <details> elements).
(() => {
  const menu = document.getElementById('menu');
  if (!menu) return;
  const close = () => { if (menu.open) { menu.open = false; menu.querySelector('summary').focus(); } };
  document.addEventListener('keydown', (e) => { if (e.key === 'Escape') close(); });
  document.addEventListener('click', (e) => { if (menu.open && !menu.contains(e.target)) menu.open = false; });
  // Opening one group closes the others, so the menu stays short on a phone.
  const groups = [...menu.querySelectorAll('details.grp')];
  for (const g of groups) g.addEventListener('toggle', () => { if (g.open) for (const o of groups) if (o !== g) o.open = false; });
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
  const fold = make('button', { type: 'button', className: 'btn' });
  const clear = make('button', { type: 'button', className: 'btn', textContent: 'Unpin all' });
  const panel = make('aside', { id: 'pins', hidden: true }, make('div', { className: 'pinhead' }, count, fold, clear), list);
  panel.setAttribute('aria-label', 'Pinned definitions');
  count.setAttribute('role', 'status');
  document.body.append(panel);
  const folded = (yes) => { list.hidden = yes; fold.textContent = yes ? 'Show' : 'Hide'; fold.setAttribute('aria-expanded', !yes); };
  folded(false);
  const update = () => { panel.hidden = !pins.size; count.textContent = `${pins.size} pinned`; clear.hidden = pins.size < 2; };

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
    folded(false); update();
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
