// Stops at every jump. <figure class="film" data-fps="24" data-stops="0 59 89 ..."> with a <video controls> and two buttons, [data-step="-1"] and [data-step="1"].
// Without this file the film still plays with the controls of the browser. It never starts by itself.
for (const box of document.querySelectorAll(".film[data-stops]")) {
  const v = box.querySelector("video"), out = box.querySelector("output");
  const stops = box.dataset.stops.split(" ").map(f => (Number(f) + 0.5) / Number(box.dataset.fps));
  const still = matchMedia("(prefers-reduced-motion: reduce)");
  let at = 0, goal = null, ready = null;
  const here = () => Math.max(0, stops.filter(s => s <= v.currentTime + 0.01).length - 1);
  const say = () => { if (out) out.textContent = `${at} / ${stops.length - 1}`; };
  const seek = t => { v.currentTime = t; };
  // The server sends whole files only, never parts of them. So the film is fetched once, after the first click, and played from memory. Otherwise one cannot jump in it, and Safari may refuse it.
  const load = () => ready ??= (async () => {
    const source = [...v.querySelectorAll("source")].find(s => v.canPlayType(s.type));
    const answer = await fetch(source.src);
    if (!answer.ok) throw new Error(answer.status);
    const film = await answer.blob();
    const known = new Promise((ok, no) => { v.addEventListener("loadedmetadata", ok, { once: true }); v.addEventListener("error", no, { once: true }); });
    v.preload = "auto";
    v.src = URL.createObjectURL(film);
    v.load();
    await known;
    failed(false);
  })().catch(e => { ready = null; v.removeAttribute("src"); failed(true); throw e; });       // the next click tries again
  // The poster stays, a short sentence says what is wrong, and the jumps in words are opened.
  const failed = yes => {
    const p = box.querySelector("[data-failed]"), words = box.querySelector("details");
    if (p) p.hidden = !yes;
    if (yes && words) words.open = true;
  };
  const watch = () => {
    if (goal !== null && v.currentTime >= stops[goal]) { v.pause(); seek(stops[goal]); at = goal; goal = null; say(); }
    else if (!v.paused) {
      if (goal === null && here() !== at) { at = here(); say(); }                        // the counter follows a film that plays on
      requestAnimationFrame(watch);
    }
  };
  v.addEventListener("play", () => {
    out?.setAttribute("aria-live", goal === null ? "off" : "polite");                    // not every jump read aloud while it plays on
    if (v.src) return requestAnimationFrame(watch);
    v.pause();
    load().then(() => v.play()).catch(() => {});
  });
  v.addEventListener("seeked", () => {
    if (goal === null) { at = here(); say(); }
  });
  box.addEventListener("click", async e => {
    const b = e.target.closest("[data-step]");
    if (!b) return;
    try { await load(); } catch { return; }
    const from = goal ?? here();                  // only now: somebody may click three times while the film is loading, and every click counts
    const next = Math.min(stops.length - 1, Math.max(0, from + Number(b.dataset.step)));
    v.pause();
    if (Number(b.dataset.step) > 0 && !still.matches && next > from) {
      if (goal !== null) seek(stops[goal]);
      goal = next;
      v.play().catch(() => { if (goal === next) { goal = null; seek(stops[next]); } });    // a newer click has its own goal
    } else {                                      // back, or for people who want less motion: only the still pictures
      goal = null;
      seek(stops[next]);
    }
  });
  say();
}
