// Human Needed (scripts/site-review.mjs): old addresses, and answers chosen on the page. Everything can be read and sent
// without this file. It sends nothing and stores nothing: the choices go into the address of a link and into a text.
(() => {
  // The landing page: an old address /review/#<id> arrives here as #<id>. Go on to the pages of that statement.
  const moveOn = () => {
    const row = document.getElementById(location.hash.slice(1));
    if (row && row.matches('main li[id]')) location.replace(row.querySelector('a').href);
  };
  addEventListener('hashchange', moveOn);
  moveOn();

  // Step 3.
  const $ = (id) => document.getElementById(id);
  const link = $('github'), take = $('take'), more = $('more'), cut = $('cut'), copy = $('copy');
  if (!link) return;
  const LIMIT = 4000; // characters of the whole address; see design.md, section 10, of the change human-needed
  const address = link.href, text = take.textContent;
  const picked = (n) => document.querySelector(`input[name="q${n}"]:checked`)?.value;
  const fill = (s) => { let n = 0; return s.replace(/Yes \/ no \/ not sure: ?/g, (blank) => { const a = picked(++n); return a ? `Answer: ${a}` : blank; }); };

  const write = () => {
    const note = more.value.trim(), url = new URL(address), q = url.searchParams;
    q.set('answers', fill(q.get('answers')));
    const chars = Array.from(note), fits = (n) => { q.set('remarks', chars.slice(0, n).join('') + (n < chars.length ? ' […]' : '')); return url.href.length <= LIMIT; };
    let short = false;
    if (note && !fits(chars.length)) {
      short = true;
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
    copy.textContent = 'Copy the text';
  };

  for (const e of document.querySelectorAll('main [data-js]')) e.hidden = false;
  for (const e of document.querySelectorAll('main [data-nojs]')) e.hidden = true;
  $('answers').addEventListener('input', write);
  addEventListener('pageshow', write); // a browser may put earlier choices back when the reader returns
  write();
  copy.addEventListener('click', async () => {
    try { await navigator.clipboard.writeText(take.textContent); copy.textContent = 'Copied'; } catch { copy.textContent = 'Please select the text and copy it'; }
  });
})();
