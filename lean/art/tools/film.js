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
    const film = await (await fetch(source.src)).blob();
    const known = new Promise((ok, no) => { v.addEventListener("loadedmetadata", ok, { once: true }); v.addEventListener("error", no, { once: true }); });
    v.preload = "auto";
    v.src = URL.createObjectURL(film);
    v.load();
    await known;
  })();
  const watch = () => {
    if (goal !== null && v.currentTime >= stops[goal]) { v.pause(); seek(stops[goal]); at = goal; goal = null; say(); }
    else if (!v.paused) requestAnimationFrame(watch);
  };
  v.addEventListener("play", () => {
    if (v.src) return requestAnimationFrame(watch);
    v.pause();
    load().then(() => v.play());
  });
  v.addEventListener("seeked", () => {
    if (goal === null) { at = here(); say(); }
  });
  box.addEventListener("click", async e => {
    const b = e.target.closest("[data-step]");
    if (!b) return;
    const from = goal ?? here();
    const next = Math.min(stops.length - 1, Math.max(0, from + Number(b.dataset.step)));
    await load();
    v.pause();
    if (Number(b.dataset.step) > 0 && !still.matches && next > from) {
      if (goal !== null) seek(stops[goal]);
      goal = next;
      v.play().catch(() => { goal = null; seek(stops[next]); });
    } else {                                      // back, or for people who want less motion: only the still pictures
      goal = null;
      seek(stops[next]);
    }
  });
  say();
}
