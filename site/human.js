// Human Needed (scripts/site-review.mjs): old addresses, and answers chosen on the page. Everything can be read and sent
// without this file. It sends nothing: the choices go into the address of a link and into a text. They are kept in this
// tab only (sessionStorage), so that a step back does not lose them, and the thanks page clears them.
(() => {
  // The landing page: an old address /review/#<id> arrives here as #<id>. Go on to the pages of that statement.
  const moveOn = () => {
    const row = document.getElementById(location.hash.slice(1));
    if (row && row.matches('main li[id]')) location.replace(row.querySelector('a').href);
  };
  addEventListener('hashchange', moveOn);
  moveOn();

  const $ = (id) => document.getElementById(id), KEY = 'human-needed';
  // The browser may refuse to keep anything. Then the pages work without it.
  const attempt = (f) => { try { return f(); } catch { return null; } };
  if ($('thanks')) attempt(() => sessionStorage.setItem(KEY, '{}')); // {} is "cleared"; no entry is "never kept"

  // Step 3.
  const link = $('github'), take = $('take'), more = $('more'), cut = $('cut'), copy = $('copy'), copied = $('copied');
  if (!link) return;
  const LIMIT = 4000; // characters of the whole address; see design.md, section 10, of the change human-needed
  const address = link.href, text = take.textContent;
  const kept = () => attempt(() => JSON.parse(sessionStorage.getItem(KEY)));
  // The key is the text without answers: it names the statement and its fingerprints, and holds the questions.
  const keep = () => {
    const chosen = [...document.querySelectorAll('#answers :checked')].map((e) => [e.name, e.value]);
    attempt(() => sessionStorage.setItem(KEY, JSON.stringify({ ...kept(), [text]: { chosen, note: more.value } })));
  };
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
    if (copied.textContent) copied.textContent = ''; // it is about an older text now
  };

  for (const e of document.querySelectorAll('main [data-js]')) e.hidden = false;
  for (const e of document.querySelectorAll('main [data-nojs]')) e.hidden = true;
  // Show what is kept, even if that is nothing.
  const restore = () => {
    const all = kept();
    if (all) {
      const { chosen = [], note = '' } = all[text] ?? {};
      for (const e of document.querySelectorAll('#answers input')) e.checked = chosen.some(([n, v]) => n === e.name && v === e.value);
      more.value = note;
    }
    write();
  };
  $('answers').addEventListener('input', () => { write(); keep(); });
  addEventListener('pageshow', restore); // a browser may bring old choices back
  restore();
  copy.addEventListener('click', async () => {
    copied.textContent = ''; // so that a second copy is announced too
    try { await navigator.clipboard.writeText(take.textContent); copied.textContent = 'Copied'; } catch { copied.textContent = 'Please select the text and copy it'; }
  });
})();
