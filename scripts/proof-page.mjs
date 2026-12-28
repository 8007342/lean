// The proof part of a problem page: the explanation with its Lean code in place, the previews, and the files.
// The design, and the reasons for it, are in plan/proofreading-ux.md. In short: what only a person can check
// (Lean statements, definitions) is open beside the text; what the kernel checked (proofs) is closed.
//
// Marks in lean/explain/*.md and in refs.json: [phrase](ref:id) for an entry of lean/explain/refs.json, and
// [phrase](lean:name) for a declaration of the problem. Both become buttons that open a preview.
// Lines that start with "- " are a list. **bold** and *italic* work too, with formulas, code and marks inside them.
import { createHash } from 'node:crypto';
import { existsSync } from 'node:fs';
import { join } from 'node:path';
import temml from 'temml';
import { ROOT, read, esc, borrowed, get, proofFiles, stepPictures } from './site-lib.mjs';
import { scene } from './characters.mjs';

export const math = (tex, displayMode = false) => temml.renderToString(tex, { displayMode, throwOnError: true });
/** **bold** and *italic*, in text that is HTML already. A star with a space on its inner side is only a star. */
export const emphasis = (s) => s.replace(/\*\*(?!\s)([^*]+?)(?<!\s)\*\*/g, '<strong>$1</strong>').replace(/(?<![\w*])\*(?![\s*])([^*]+?)(?<!\s)\*(?![\w*])/g, '<em>$1</em>');
const SHORT = 12, LONG = 40, PHRASE = 44; // lines of a definition shown whole; lines still coloured; letters in a phrase

const BODY = /(:=( by)?| where)$/; // the line after which the body of a definition or structure starts
/** The line at which the body starts: after a line as above, or at the first case “| … =>”. It is d.at if there is none. */
const bodyOf = (f, d) => { const l = f.lines.slice(d.at, d.end), i = l.findIndex((x) => BODY.test(x)), k = l.findIndex((x) => /^\s+\| /.test(x)); return d.at + (k > 0 && (i < 0 || k <= i) ? k : i + 1); };

// ---- reading Lean files --------------------------------------------------------------------------
const MODS = String.raw`(?:(?:private|protected|noncomputable|local|scoped(?:\[[^\]]*\])?)\s+)*`;
const DECL = new RegExp(String.raw`^(?:@\[[^\]]*\]\s*)*${MODS}(theorem|lemma|def|abbrev|instance|structure|class|inductive|notation)\b\s*(.*)$`);

// The declarations of a file, as line numbers: [start, end) with any docstring; `at` is the line of the keyword;
// `split` is the first line of the proof of a theorem.
export function declarations(src) {
  const L = src.trimEnd().split('\n');
  const out = [];
  let floor = 0;
  for (let i = 0; i < L.length; i++) {
    if (L[i].startsWith('/-!')) { while (i < L.length && !/-\/\s*$/.test(L[i])) i++; continue; } // a comment about the file
    const m = L[i].match(DECL);
    if (!m) continue;
    let start = i;
    for (;;) { // take in attributes, `open … in` and the docstring above
      let j = start - 1;
      while (j >= floor && L[j] === '') j--;
      if (j < floor) break;
      if (/^(open|set_option|variable) .* in$/.test(L[j])) { start = j; continue; }
      if (j !== start - 1) break;
      if (/^(@\[.*\]|noncomputable)$/.test(L[j])) { start = j; continue; }
      if (!/-\/$/.test(L[j])) break;
      while (j >= floor && !/^\/-/.test(L[j])) j--;
      if (j < floor || !L[j].startsWith('/--')) break;
      start = j;
    }
    let end = i + 1;
    while (end < L.length && (L[end] === '' || /^[\s|]/.test(L[end]))) end++;
    while (L[end - 1] === '') end--;
    const kind = m[1];
    // An instance needs no name in Lean. Here it is called instance-1, instance-2, … in the order of the file.
    const nameless = kind === 'instance' && /^\s*[:({[]/.test(m[2]);
    const name = nameless ? `instance-${out.filter((d) => d.nameless).length + 1}` : kind === 'notation' ? `notation-${m[2].match(/=>\s*(\S+)/)[1]}` : m[2].match(/^[^\s({[:]+/)[0].replace(/^\w+\.variants\./, '');
    const d = { kind, name, start, at: i, end, ...(nameless && { nameless }) };
    if (kind === 'theorem' || kind === 'lemma') {
      let s = L.slice(i, end).findIndex((l) => /:=(\s*by)?$/.test(l));
      // A proof on the line of its statement cannot be folded: all of it is shown with the statement.
      if (s < 0 && / := \S/.test(L[end - 1])) s = end - i - 1;
      // A proof by pattern matching starts at its first `| case =>` line.
      if (s < 0) { const c = L.slice(i, end).findIndex((l) => /^\s*\|.*=>/.test(l)); if (c > 0) s = c - 1; }
      // Else the proof starts at the first `:=` outside brackets, in the middle of a line: `:= fun x => by`. That line stays with the statement.
      if (s < 0) { let depth = 0; s = L.slice(i, end).findIndex((l) => [...l.matchAll(/[([{⟨]|[)\]}⟩]|:=/g)].some(([c]) => { if (c === ':=') return depth === 0; depth += /[([{⟨]/.test(c) ? 1 : -1; return false; })); }
      if (s < 0) throw new Error(`${name}: cannot see where its proof starts`);
      d.split = i + s + 1;
    }
    if (kind === 'notation') d.token = m[2].match(/"([^"]+)"/)[1].trim();
    const doc = L.slice(start, i).join('\n').match(/\/--\s*([\s\S]*?)\s*-\//);
    if (doc) d.doc = doc[1].replace(/\s*\n\s*/g, ' ');
    out.push(d);
    floor = end;
    i = end - 1;
  }
  return out;
}

export const gitSha = (text) => createHash('sha1').update(`blob ${Buffer.byteLength(text)}\0`).update(text).digest('hex');

// Two files of one proof may each have a private lemma of the same name, as NS2D/Compactness.lean and NS2D/TimeDeriv.lean do.
// On a page every name leads to one place, so the later one is called by its file too. `bare` is the name in the file.
export function distinct(files) {
  const seen = new Set();
  for (const f of files) for (const d of f.decls) {
    d.bare ??= d.name;
    if (seen.has(d.name)) d.name = `${f.id}.${d.name}`;
    seen.add(d.name);
  }
  return files;
}
// A very long proof would make a page that a telephone cannot load. Then the declarations that no step shows stand there
// with their statements only, and so do those of the steps whose proofs are LONG. Each such proof is a link to its file. The length is in characters of Lean.
// Many short declarations make a page long too: each has a box of its own, its links and its preview. So more than 90 of them,
// with the definitions of the statement (`defs`), count as very long.
const DECLARATION = /^(?:@\[[^\]]*\] )?(?:private |noncomputable )*(?:theorem|lemma|def|instance|structure|inductive|abbrev)\b/gm;
export const isLong = (sources, defs = []) => sources.reduce((n, s) => n + s.length, 0) > 60000 || [...sources, ...defs].reduce((n, s) => n + (s.match(DECLARATION) ?? []).length, 0) > 90;

// Every Lean file of a problem, in the order of the page.
function leanFiles(module) {
  const base = 'lean/LeanBoard';
  const stmt = `${base}/Statements/${module}.lean`;
  const defs = [...read(stmt).matchAll(/^import LeanBoard\.Defs\.(\w+)$/gm)].map((m) => `${base}/Defs/${m[1]}.lean`);
  const [main, ...lemmas] = proofFiles(module);
  return [[stmt, 'stmt'], ...defs.map((d) => [d, 'defs']), [main, 'main'], ...lemmas.map((l) => [l, 'lemma'])]
    .map(([path, role]) => {
      const src = read(path);
      return { path, role, src, id: path.split('/').pop().replace('.lean', ''), sha: gitSha(src), lines: src.trimEnd().split('\n'), decls: declarations(src) };
    });
}

// ---- which declarations a piece of code names ------------------------------------------------------
const quote = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
const WORD = String.raw`\p{L}\p{N}_'`;
// A text search, not Lean's own answer, so the page says "definitions in this statement" and no more.
export function named(code, all, self, inProof) {
  const text = code.replace(/--.*$/gm, '');
  const own = new Set([...all.values()].map((d) => d.name));
  return [...all.values()].filter((d) => {
    if (d.name === self) return false;
    if (d.token) return text.includes(d.token);
    if (d.name.length === 1) {
      // One letter is usually a variable: never in proofs, and not where the statement binds it.
      const binder = new RegExp(String.raw`(?:[({⦃,]|∀|∃|fun)\s*(?:[${WORD}]+\s+)*${quote(d.name)}(?:\s+[${WORD}]+)*\s*(?::|∈|=>|,)`, 'u');
      if (inProof || binder.test(text)) return false;
    }
    if (new RegExp(`(?<![${WORD}.])${quote(d.name)}(?![${WORD}])`, 'u').test(text)) return true;
    const dot = d.name.lastIndexOf('.');
    if (dot < 0) return false;
    const [head, last] = [d.name.slice(0, dot), quote(d.name.slice(dot + 1))];
    // `h.lemma` for `Type.lemma`; the bare last part only when the first part is an opened namespace.
    return new RegExp(own.has(head) ? `\\.${last}(?![${WORD}])` : `(?<![${WORD}])${last}(?![${WORD}])`, 'u').test(text);
  });
}

// Two files may define the same name, as Defs/Dominoes.lean and Gomory/Tiling.lean do with `board`. Which one does the code of file `f` mean?
// The one that it writes with its namespace. Else the one of the file itself, of its namespace, or of its side: a statement and its definitions
// cannot use the proof, and a proof has its own.
export function meant(list, f, code, all, self) {
  const ahead = (g) => g.role === 'stmt' || g.role === 'defs', space = (g) => /^namespace (\S+)$/m.exec(g.src)?.[1];
  const full = (x) => space(x.file) && new RegExp(`(?<![${WORD}])${quote(space(x.file).split('.').at(-1))}\\.${quote(x.bare)}(?![${WORD}])`, 'u').test(code), rules = [full, (x) => x.file === f, (x) => space(x.file) === space(f), (x) => ahead(x.file) === ahead(f)];
  const found = [...all.values()].filter((x) => list.includes(x) || (x.name !== self && list.some((y) => y.bare && y.bare === x.bare) && full(x)));
  return found.filter((x) => {
    const same = found.filter((y) => x.bare && y.bare === x.bare);
    return same.length < 2 ? ahead(x.file) || !ahead(f) : rules.reduce((g, rule) => (g.some(rule) ? g.filter(rule) : g), same).includes(x);
  });
}

// ---- the page ----------------------------------------------------------------------------------------
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
const chip = (label, body) => body.length ? `<p class="small">${label} ${body.join(', ')}</p>` : '';
const KIND = { term: 'Term', mathlib: 'In Mathlib', paper: 'Paper or source' };
const MARK = /\[((?:\$[^$]*\$|[^\]$])+)\]\((ref|lean):([^)\s]+)\)/g;

export class ProofPage {
  // `colour(src)` gives the <pre> of a whole file in colour; `figures` holds the drawings by name.
  constructor({ p, module, refs, colour, figures }) {
    Object.assign(this, { p, module, refs, figures });
    this.level = p.check?.level;
    this.files = module ? leanFiles(module) : [];
    distinct(this.files.filter((f) => f.role !== 'stmt'));
    this.long = isLong(this.files.filter((f) => f.role === 'main' || f.role === 'lemma').map((f) => f.src), this.files.filter((f) => f.role === 'defs').map((f) => f.src));
    this.queue = []; // previews to write, in the order the page first asks for them
    this.asked = new Set();
    this.all = new Map();
    for (const f of this.files) {
      f.html = colour(f.src).match(/<code>([\s\S]*)<\/code>/)[1].split('\n');
      if (f.html.length !== f.lines.length) throw new Error(`${f.path}: colouring changed the number of lines`);
      if (f.role === 'stmt') continue; // its theorem is declared again, with its proof, in the main file
      for (const d of f.decls) {
        if (this.all.has(d.name)) throw new Error(`${f.path}: ${d.name} is declared twice`);
        this.all.set(d.name, Object.assign(d, { file: f, home: f.role === 'defs' ? 'claim' : 'file' }));
      }
    }
    const path = `lean/explain/${p.id}.md`;
    this.text = existsSync(join(ROOT, path)) ? read(path) : null;
    if (this.text) this.readSteps(path);
  }

  readSteps(path) {
    const [head, ...steps] = this.text.split(/^## /m);
    [, this.by, this.intro] = head.match(/^by: (.+)\n([\s\S]*)$/);
    this.steps = steps.map((s, i) => {
      const [title, ...rest] = s.split('\n');
      if (title.search(MARK) >= 0) throw new Error(`${path}: a title may not hold a mark: ${title}`);
      let body = rest.join('\n');
      const take = (key) => { const m = body.match(new RegExp(`^${key}: (.+)$`, 'm')); if (m) body = body.replace(m[0], ''); return m?.[1]; };
      const names = (take('lean') ?? '').split(', ').filter(Boolean);
      const figure = take('figure');
      if (figure && this.figures && !this.figures[figure]) throw new Error(`${path}: no figure called ${figure} (lean/figures/${figure}.html)`);
      for (const n of names) {
        const d = this.all.get(n);
        if (!d) throw new Error(`${path}: no Lean declaration called ${n}`);
        if (d.home === 'file') d.home = i + 1;
      }
      return { n: i + 1, title, body, names, figure };
    });
  }

  // ---- text ----
  trigger(kind, id, phrase, cls = 'ref') {
    let title;
    if (kind === 'ref') {
      const r = this.refs[id];
      if (!r) throw new Error(`${this.p.id}: no reference called ${id} in lean/explain/refs.json`);
      title = `${KIND[r.kind]}: ${r.label}`;
    } else {
      const d = this.all.get(id);
      if (!d) throw new Error(`${this.p.id}: no Lean declaration called ${id}`);
      title = `${this.what(d)}: ${this.label(d)}`;
    }
    const pv = kind === 'ref' ? `pv-ref-${id}` : `pv-decl-${id}`;
    if (!this.asked.has(pv)) { this.asked.add(pv); this.queue.push([kind, id]); }
    return `<button type="button" class="${cls}" popovertarget="${esc(pv)}" title="${esc(title)}">${phrase}</button>`;
  }
  name(d) { return this.trigger('lean', d.name, `<code>${esc(this.label(d))}</code>`, 'ref code'); }
  label(d) { return d.token ? `${d.token}…${d.token.endsWith('(') ? ')' : ''}` : d.name; }
  what(d) {
    if (d.kind === 'notation') return 'Lean notation';
    if (d.split === undefined) return 'Lean definition';
    return this.level === 'kernel-checked' ? 'Lean lemma, proved here' : 'Lean lemma';
  }
  inline(text) {
    const kept = [];
    const t = text.replace(MARK, (_, phrase, kind, id) => {
      if (phrase.replace(/\$/g, '').length > PHRASE) throw new Error(`${this.p.id}: the marked phrase is too long for one line: ${phrase}`);
      kept.push(this.trigger(kind, id, this.inline(phrase)));
      return `\uE000${kept.length - 1}\uE001`;
    });
    const keep = (html) => `\uE000${kept.push(html) - 1}\uE001`;
    const back = (s) => s.replace(/\uE000(\d+)\uE001/g, (_, i) => back(kept[i]));
    // Formulas and code are put aside first, so that a star inside them stays a star.
    return back(emphasis(t.split(/(\$[^$]+\$)/).map((x) => (x.startsWith('$') ? keep(math(x.slice(1, -1))) : esc(x).replace(/`([^`]+)`/g, (_, c) => keep(`<code>${c}</code>`)))).join('')));
  }
  // Paragraphs. A display formula stands between them, with its source, because <details> may not sit in a <p>.
  prose(text) {
    return text.trim().split(/\n\n+/).filter(Boolean).map((para) => {
      const list = para.search(/^- /m); // lines that start with "- " are a list, after any lead-in
      if (list >= 0) {
        const items = para.slice(list + 2).split(/\n- /);
        if (items.some((x) => x.includes('$$'))) throw new Error(`${this.p.id}: a display formula cannot stand in a list`);
        const lead = para.slice(0, list).trim();
        return `${lead ? `<p>${this.inline(lead)}</p>\n` : ''}<ul>${items.map((x) => `<li>${this.inline(x.trim())}</li>`).join('\n')}</ul>`;
      }
      let seen = false;
      return para.split(/(\$\$[\s\S]+?\$\$)/).map((x) => {
        if (!x.trim()) return '';
        if (x.startsWith('$$')) {
          seen = true;
          const tex = x.slice(2, -2);
          return `<div class="eq">${math(tex, true)}<details class="tex"><summary>LaTeX source</summary><pre class="plain"><code>${esc(tex.trim())}</code></pre></details></div>`;
        }
        return `<p${seen ? ' class="cont"' : ''}>${this.inline(x.trim())}</p>`;
      }).join('\n');
    }).join('\n');
  }

  // ---- code ----
  mark() {
    return this.level === 'kernel-checked' ? '<span class="mark">✓ Checked by the Lean kernel</span>'
      : this.level === 'unfinished' ? '<span class="open">Full check pending</span>' : '<span class="open">Not accepted yet</span>';
  }
  code(f, a, b, attrs = 'class="shiki"') { return `<pre ${attrs}><code>${f.html.slice(a, b).join('\n')}</code></pre>`; }
  where(d) { return d.home === 'claim' ? 'with the statement' : d.home === 'file' ? `in ${d.file.id}.lean` : `in step ${d.home}`; }
  // A private declaration can be used in its own file only.
  seen(f) { return (x) => x.file === f || !/^(?:@\[[^\]]*\]\s*)*private /.test(x.file.lines[x.at]); }
  // The search is by names, so `.IsTrue` can look like another one of ours. Nothing can use what stands after it in its own file.
  uses(d) { return this.named(d.file, d.at, d.split ?? d.end, d.name, false).filter((x) => x.file !== d.file || x.at < d.at); }
  named(f, from, to, self, inProof) { const code = f.lines.slice(from, to).join('\n'); return meant(named(code, this.all, self, inProof).filter(this.seen(f)), f, code, this.all, self); }

  // A declaration of a very long proof that no step shows: its statement, or the whole definition, without colours.
  brief(d) {
    const f = d.file;
    return `<div class="target" id="decl-${esc(d.name)}"><pre class="plain stmt"><code>${esc(f.lines.slice(d.start, d.split ?? d.end).join('\n'))}</code></pre>${this.proofAway(d)}</div>`;
  }
  proofAway(d) {
    const n = d.split === undefined ? 0 : d.end - d.split;
    return n ? `<p class="small">Lean proof, ${plural(n, 'line')}, from line ${d.split + 1} of <a href="/blob/${d.file.sha}.txt">the file</a>.</p>` : '';
  }

  // The one full copy of a declaration.
  block(d) {
    const f = d.file;
    const id = `decl-${esc(d.name)}`;
    const defs = chip('Definitions in this statement:', this.uses(d).filter((x) => x.split === undefined).map((x) => this.name(x)));
    const context = f.lines.slice(0, d.start).map((l, i) => [l, i]).filter(([l]) => /^variable /.test(l) && !l.endsWith(' in'))
      .map(([, i]) => this.code(f, i, i + 1, 'class="shiki stmt ctx"')).join('');
    if (d.split === undefined) {
      const n = d.end - d.start;
      let code = this.code(f, d.start, d.end, 'class="shiki stmt"');
      if (n > SHORT) {
        const cut = bodyOf(f, d);
        if (cut === d.at) throw new Error(`${d.name}: cannot see where its body starts`);
        const rest = d.end - cut;
        code = `${this.code(f, d.start, cut, 'class="shiki stmt"')}
<details class="pf"><summary>The rest of this definition, ${plural(rest, 'line')}</summary><div class="target">${rest > LONG
    ? `<p class="small">Shown without colours, because it is long.</p><pre class="plain" tabindex="0" role="group" aria-label="The rest of ${esc(d.name)}"><code>${esc(f.lines.slice(cut, d.end).join('\n'))}</code></pre>`
    : this.code(f, cut, d.end, `class="shiki" tabindex="0" role="group" aria-label="The rest of ${esc(d.name)}"`)}</div></details>`;
      }
      return `<details class="decl" open><summary>${this.what(d)}: <code>${esc(this.label(d))}</code></summary>
<div class="target" id="${id}">${context}${code}
${defs.replace('in this statement', 'it uses')}</div></details>`;
    }
    const proof = f.lines.slice(d.split, d.end);
    if (this.long && f.role === 'lemma' && proof.length > LONG) return `<details class="decl" open><summary>Lean statement: <code>${esc(d.name)}</code></summary>
<div class="target" id="${id}">${context}${this.code(f, d.start, d.split, 'class="shiki stmt"')}
${defs}${this.proofAway(d)}</div></details>`;
    const used = this.named(f, d.split, d.end, d.name, true).filter((x) => x.split !== undefined);
    const notes = f.role === 'lemma' && /^\/-!/m.test(f.src) && d.home !== 'file' ? `<p class="small"><a href="#lean-${f.id}">Notes in the file</a></p>` : '';
    if (!proof.length) return `<details class="decl" open><summary>Lean statement: <code>${esc(d.name)}</code></summary>
<div class="target" id="${id}">${context}<div id="code-${esc(d.name)}">${this.code(f, d.start, d.split, 'class="shiki stmt"')}</div>
${defs}<p class="small">The proof is on the same line. ${this.mark()}</p>${notes}</div></details>`;
    return `<details class="decl" open><summary>Lean statement: <code>${esc(d.name)}</code></summary>
<div class="target" id="${id}">${context}${this.code(f, d.start, d.split, 'class="shiki stmt"')}
${defs}<details class="pf"><summary>Lean proof, ${plural(proof.length, 'line')} ${this.mark()}</summary>
<div class="target" id="code-${esc(d.name)}">${this.code(f, d.split, d.end, `class="shiki" tabindex="0" role="group" aria-label="Lean proof of ${esc(d.name)}"`)}
${chip('The proof uses:', used.map((x) => (this.long ? `<a href="#decl-${esc(x.name)}"><code>${esc(x.name)}</code></a>` : this.name(x))))}${notes}</div></details></div></details>`;
  }

  // ---- sections ----
  // The statement: the formula beside the Lean text, then the definitions that the Lean text uses. `formula` is HTML.
  claim(formula) {
    const [stmt] = this.files;
    if (!stmt) return formula;
    const t = stmt.decls[0];
    const defs = this.files.filter((f) => f.role === 'defs');
    const context = stmt.lines.findIndex((l) => /^variable /.test(l));
    const own = this.named(stmt, t.at, t.split, t.name, false).filter((x) => x.split === undefined);
    return `<p>The same claim twice: as a mathematician writes it, and as Lean reads it. The proof is about the Lean text only. If the two do not say the same, the proof proves something else.</p>
<div class="beside"><div>${formula}</div>
<div class="inlean claim"><h3 id="claim">In Lean</h3>
<details class="decl" open><summary>Lean statement, locked: <code>${esc(t.name)}</code></summary><div class="target" id="statement-${stmt.id}">
${context < 0 ? '' : this.code(stmt, context, context + 1, 'class="shiki stmt ctx"')}${this.code(stmt, t.start, t.end, 'class="shiki stmt"')}
${chip('Definitions in this statement:', own.map((x) => this.name(x)))}<p class="small">It ends in <code>sorry</code> on purpose: this file only fixes what has to be proved.</p></div></details></div></div>
${defs.length ? `<div class="inlean"><h3>The definitions in this statement</h3>
<p>Words such as these are where a Lean statement can go wrong without anyone noticing.</p>
${defs.map((f) => `<div class="target" id="defs-${f.id}">${f.decls.map((d) => this.block(d)).join('\n')}</div>`).join('\n')}</div>` : ''}`;
  }

  explanation() {
    if (!this.steps) return `${scene('building')}<p>No explanation has been written yet.</p>`;
    const seen = new Set();
    const step = (s) => {
      const lean = s.names.map((n) => {
        const d = this.all.get(n);
        if (d.home === s.n && !seen.has(n)) { seen.add(n); return this.block(d); }
        return `<p class="small">${this.name(d)}, shown in full ${this.where(d)}.</p>`;
      }).join('\n');
      return `<li class="pstep" id="proof-${s.n}"><h3>${this.inline(s.title)} <a class="self" href="#proof-${s.n}" aria-label="Link to step ${s.n}">#</a></h3>
${stepPictures(this.p.id, s.n)}${this.prose(s.body)}${s.figure ? this.figures[s.figure] : ''}
<div class="inlean">${lean ? `<p class="small">In Lean. Compare it with the text above.</p>\n${lean}` : '<p class="small">No Lean declaration belongs to this step.</p>'}</div></li>`;
    };
    return `<p class="note">Explanation written by ${esc(this.by)}. No human has proof-read it yet. Lean checks proofs. It does not check this text, or that a Lean statement says what the text says. Please compare the two. <span class="hint">Phrases with a dotted line open a note in place.</span></p>
${this.prose(this.intro)}
<p><button type="button" class="btn" id="hide-lean" hidden>Hide the Lean statements</button></p>
<ol class="proof">${this.steps.map(step).join('\n')}</ol>`;
  }

  // Every file in order. A declaration that lives elsewhere on the page is one line here.
  filesSection() {
    const one = (f) => {
      const parts = [];
      let at = 0;
      const plain = (a, b) => { while (a < b && !f.lines[a]) a++; while (b > a && !f.lines[b - 1]) b--; if (a < b) parts.push(this.code(f, a, b, 'class="shiki stmt"')); };
      for (const d of f.decls) {
        plain(at, d.start);
        if (f.role === 'stmt') parts.push('<p class="small">The locked statement, shown in full with the formula above.</p>');
        else parts.push(d.home === 'file' ? (this.long && f.role === 'lemma' ? this.brief(d) : this.block(d)) : `<p class="small">${this.name(d)}, shown in full ${this.where(d)}.</p>`);
        at = d.end;
      }
      plain(at, f.lines.length);
      const lemma = f.decls.find((d) => d.split !== undefined && !/^private /.test(f.lines[d.at]));
      const title = { stmt: 'The statement, in its own locked file', defs: 'The definitions it uses', main: this.files.some((x) => x.role === 'lemma') ? 'The main proof, which joins the lemmas' : 'The proof',
        lemma: lemma ? `Lemma ${lemma.name}` : `${f.id}.lean` }[f.role];
      const open = f.role === 'main' && !this.steps;
      return `<details class="file"${open ? ' open' : ''}><summary>${esc(title)} ${f.role === 'main' || f.role === 'lemma' ? this.mark() : ''}</summary>
<div class="target" id="${f.role === 'stmt' ? 'file-statement-' : f.role === 'defs' ? 'file-defs-' : 'lean-'}${f.id}"><p class="small"><a href="/blob/${f.sha}.txt">The whole file as plain text</a></p>
${parts.join('\n')}</div></details>`;
    };
    return `<p>Everything the steps do not show is here, file by file${this.long ? '. This proof is very long, so most of its lemmas stand on this page without their proofs. Each file has them in full.' : ', in the order Lean reads it.'}</p>\n${this.files.map(one).join('\n')}${this.others()}`;
  }

  // The files that this proof takes from the proofs of other theorems stand on their pages, not here.
  others() {
    const modules = JSON.parse(read('lean/problems.json')).problems;
    const list = this.module ? Object.entries(borrowed(this.module)) : [];
    if (!list.length) return '';
    return `\n<p id="other-files">This proof also rests on lemmas that stand on other pages:</p>\n<ul>${list.map(([m, files]) => {
      const p = get().problems.find((x) => x.id === modules.find((y) => y.module === m)?.id);
      if (!p) throw new Error(`${this.p.id}: ${files[0]} belongs to no problem of lean/problems.json`);
      return `<li>${plural(files.length, 'file')} of <a href="/p/${p.id}/#lean">${esc(p.title)}</a>: ${files.map((f) => `<code>${esc(f.replace('lean/LeanBoard/', ''))}</code>`).join(', ')}</li>`;
    }).join('\n')}</ul>`;
  }

  // Call last: it writes a preview for everything the page has asked for, and for what those ask for in turn.
  previews() {
    const out = [];
    for (let i = 0; i < this.queue.length; i++) {
      const [kind, id] = this.queue[i];
      const pv = esc(kind === 'ref' ? `pv-ref-${id}` : `pv-decl-${id}`);
      let what, title, body;
      if (kind === 'ref') {
        const r = this.refs[id];
        if (r.url && !/^https:\/\//.test(r.url)) throw new Error(`refs.json: ${id}: the link must be https`);
        const link = r.url ? `<p><a href="${esc(r.url)}" target="_blank" rel="noopener">${r.kind === 'mathlib' ? 'Mathlib documentation' : `Open the source on ${esc(new URL(r.url).host)}`} (new tab)</a></p>` : r.kind === 'paper' ? '<p>No link available.</p>' : '';
        what = KIND[r.kind]; title = this.inline(r.label);
        body = `${r.decl ? `<p><code>${esc(r.decl)}</code></p>` : ''}${r.lean ? `<pre class="plain stmt"><code>${esc(r.lean)}</code></pre>` : ''}${r.where ? `<p>${esc(r.where)}</p>` : ''}
${this.prose(r.text)}${link}${r.kind === 'term' ? '' : '<p class="small">Summary written for this page, not a quotation.</p>'}`;
      } else {
        const d = this.all.get(id);
        const f = d.file;
        const until = d.split ?? (d.end - d.at > SHORT ? bodyOf(f, d) : d.end);
        what = this.what(d); title = `<code>${esc(this.label(d))}</code>`;
        let doc = '';
        if (d.doc) { try { doc = this.prose(d.doc); } catch { doc = `<p>${esc(d.doc)}</p>`; } }
        body = `${doc}<pre class="plain stmt"><code>${esc(f.lines.slice(d.at, until).join('\n'))}</code></pre>
${chip('It uses:', this.uses(d).filter((x) => x.split === undefined).map((x) => this.name(x)))}<p><a href="#decl-${esc(d.name)}">Full code, ${this.where(d)}</a></p>`;
      }
      out.push(`<div popover class="pv" id="${pv}" role="dialog" aria-labelledby="${pv}-h"><div class="pvbar"><span class="small">${what}</span>
<button type="button" class="btn pin" hidden>Pin</button><button type="button" class="btn" popovertarget="${pv}" popovertargetaction="hide">Close</button></div>
<h3 id="${pv}-h" tabindex="-1" autofocus>${title}</h3>
${body}</div>`);
    }
    return out.length ? `<section id="refs"><h2>References and definitions</h2>\n${out.join('\n')}</section>` : '';
  }
}
