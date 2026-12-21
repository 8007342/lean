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
  const isOpen = (pv) => pv.matches(':popover-open');
  const pinButton = (pv) => pv.querySelector('.pin');
  const unmark = (pv) => { pv.classList.remove('pinned'); pinButton(pv).setAttribute('aria-pressed', 'false'); };
  const close = (pv) => { pv.hidePopover(); from.get(pv)?.focus({ preventScroll: true }); };
  // Changing the attribute closes the preview, so it is shown again.
  const pin = (pv, on) => {
    if (on) for (const o of document.querySelectorAll('.pv.pinned')) o.hidePopover();
    pv.popover = on ? 'manual' : 'auto';
    pv.classList.toggle('pinned', on);
    pinButton(pv).setAttribute('aria-pressed', on);
    if (!isOpen(pv)) pv.showPopover({ source: from.get(pv) });
    pinButton(pv).focus({ preventScroll: true });
  };
  for (const b of document.querySelectorAll('.pin')) b.hidden = false;

  document.addEventListener('click', (e) => {
    const ref = e.target.closest('.ref'), pinner = e.target.closest('.pin'), link = e.target.closest('a[href^="#"]');
    if (ref) from.set(document.getElementById(ref.getAttribute('popovertarget')), ref);
    if (pinner) pin(pinner.closest('.pv'), pinner.getAttribute('aria-pressed') !== 'true');
    if (link) {
      for (const pv of document.querySelectorAll('.pv:popover-open:not(.pinned)')) pv.hidePopover();
      openAt(link.getAttribute('href'));
    }
  });
  document.addEventListener('keydown', (e) => {
    if (e.key !== 'Escape' || $('.pv:popover-open:not(.pinned)')) return;
    const pv = $('.pv.pinned:popover-open');
    if (pv) close(pv);
  });
  document.addEventListener('toggle', (e) => { // does not bubble, so it is caught on the way down
    const pv = e.target;
    if (!pv.classList?.contains('pv')) return;
    if (!isOpen(pv)) { if (pv.classList.contains('pinned')) { unmark(pv); pv.popover = 'auto'; } return; }
    // A sheet at the bottom must not cover the phrase it belongs to.
    const b = from.get(pv), box = pv.getBoundingClientRect();
    if (!b || b.closest('.pv') || pv.classList.contains('pinned') || box.width < innerWidth - 40) return;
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
