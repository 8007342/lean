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
