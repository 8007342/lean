---
id: web/math-rendering
claim: >
  For a Flutter web board with a few short formulas, keeping flutter_math_fork behind one wrapper, with
  build-time checks, spoken labels, copyable TeX and a bundled Lean font, costs less than moving to
  KaTeX, MathJax or MathML in HTML views.
applies_to: [formula-rendering, lean-code-display, accessibility, offline-use]
tags: [flutter-web, latex, katex, mathjax, mathml, lean4, fonts]
sources:
  - url: https://github.com/simpleclub/flutter_math
    kind: primary-report
    title: flutter_math_fork repository, README, changelog, issues and unsupported list
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://api.flutter.dev/flutter/widgets/HtmlElementView-class.html
    kind: primary-report
    title: HtmlElementView class, Flutter API
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://docs.flutter.dev/ui/accessibility/web-accessibility
    kind: primary-report
    title: Web accessibility, Flutter documentation
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
  - url: https://github.com/mathjax/MathJax-docs/blob/HEAD/upgrading/whats-new-4.0/explorer.rst
    kind: primary-report
    title: MathJax 4, Expression Explorer Updated and On by Default
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-20
authority: primary
strength: expert-opinion
since: 2026-12-20
last_verified: 2026-12-20
status: current
origin: project
---
# Rendering maths and Lean code on the board

## How to read this file

- **[O]** I opened the source.
- **[M]** I measured it on 2026-12-20 from the published npm, pub.dev or font files.
- **Inference** marks my own reasoning. I did not run the app, a browser, a phone or a screen reader, so
  there are **no performance or speech measurements** here.

## What the board does today

From `lib/src/board_page.dart` and `lean/problems.json`:

- One `Math.tex` per problem page, in a horizontal scroller, falling back to the raw LaTeX on error.
- Lean code in a `SelectableText` with `fontFamily: 'monospace'`. No highlighting, no bundled font.
- Six short formulas. KaTeX 0.19.1 and Temml 0.14.1 both parse all six without error **[M]**. I did not
  test them in `flutter_math_fork`.

## Comparison

| Option | Latest release | Licence | Extra download | Screen readers | Select and copy |
|---|---|---|---|---|---|
| **flutter_math_fork** | 0.7.4, 2025-05-21 | Apache-2.0 | 640 KB of font files, uncompressed | Nothing exposed | `SelectableMath`, marked experimental, copies TeX |
| **KaTeX** in an HTML view | 0.19.1, 2026-10-23 | MIT | 76 KB JS + 4 KB CSS gzipped, plus the fonts used (260 KB for all 20) | Hidden MathML by default | Native browser selection (inference) |
| **MathJax 4** in an HTML view | 4.1.3, 2026-07-03 | Apache-2.0 | 281 KB gzipped (`tex-chtml.js`) or 615 KB (`tex-svg.js`), plus any fonts and speech files loaded later | Best: speech and braille labels, explorer | Not tested |
| **Pre-rendered MathML** (Temml at build time) | 0.14.1, 2026-12-09 | MIT | 104-557 characters per formula here; optional maths font | Native MathML | Native browser selection (inference) |
| **Pre-rendered SVG** (MathJax at build time) | as MathJax | Apache-2.0 | Not measured | Needs a text label (inference) | None as text (inference) |
| **flutter_tex** | 5.3.0, 2026-10-09 | BSD-3-Clause | Bundles MathJax | Not checked | Not checked |

Sources:

- Versions and licences **[O]**: <https://pub.dev/packages/flutter_math_fork>,
  <https://pub.dev/packages/flutter_tex>, <https://registry.npmjs.org/katex>,
  <https://registry.npmjs.org/mathjax>, <https://registry.npmjs.org/temml>.
- Sizes **[M]**: files inside those packages, compressed with `gzip -9`.
- Other Flutter packages **[O]**: `katex_flutter` was last released in 2020 and is tagged incompatible with
  Dart 3 (<https://pub.dev/packages/katex_flutter>); `catex` is discontinued in favour of
  `flutter_math_fork` (<https://pub.dev/packages/catex>); `latext` describes itself as built on
  flutter_math (<https://pub.dev/packages/latext>).

### flutter_math_fork in detail

- **Maintenance: slow.** The last two releases only add support for Flutter 3.27 and 3.32 **[O]**
  (<https://pub.dev/packages/flutter_math_fork/changelog>). The last commit I saw is dated 2026-06-02, with
  no release since **[O]** (<https://github.com/simpleclub/flutter_math/commits>). This repo pins Flutter
  3.47.7.
- It still has about 368,000 downloads in 30 days **[O]**
  (<https://pub.dev/api/packages/flutter_math_fork/score>).
- **Coverage.** A Dart port of the KaTeX parser. Unsupported: `\href`, `\smash`, `\mathchoice`, `\pmb`,
  `gather`, `Vmatrix` and others **[O]**
  (<https://github.com/simpleclub/flutter_math/blob/HEAD/doc/unsupported.md>).
- **Open issue titles** include `\operatorname` "seems to be broken", `align` not supported, a layout
  error with `\frac` and `\sqrt`, and "this package is also not being mainteined" **[O]**
  (<https://github.com/simpleclub/flutter_math/issues>). I read titles only.
- **Web.** The README still says it is "expected to break with CanvasKit backend" **[O]**
  (<https://github.com/simpleclub/flutter_math>). The changelog says 0.3.3 fixed "all SVG-related bugs on
  web" **[O]**. Inference: the README line is out of date. Check `\sqrt` and tall brackets by eye.
- **Accessibility.** A search of the 0.7.4 source finds no use of Flutter's Semantics API **[M]**.
  Inference: a screen reader gets nothing from a formula.

### HTML inside Flutter

- Flutter's documentation calls embedding HTML "a potentially expensive operation" that "should be avoided
  when a Flutter equivalent is possible". Each split of the canvas around HTML costs memory and speed, and
  browsers limit how many there can be **[O]**
  (<https://api.flutter.dev/flutter/widgets/HtmlElementView-class.html>).
- The widget needs bounded constraints from its parent **[O]** (same page). Inference: the height of each
  formula must be measured in the browser and passed back to Flutter.
- Inference: one formula per page is affordable. Formulas in the problem *list* would not be.
- Inference: widget tests run on the Dart VM and cannot show an HTML view, so the code needs a conditional
  import and a fallback.

### Accessibility

- Flutter web accessibility is **off by default**. The user must press an invisible "Enable accessibility"
  button, or the app can call `SemanticsBinding.instance.ensureSemantics()` **[O]**
  (<https://docs.flutter.dev/ui/accessibility/web-accessibility>). Inference: until that is on, accessible
  maths alone does not make the page accessible.
- **MathJax 4** turns its explorer on by default and writes speech into `aria-label` and
  `aria-braille-label`. Its authors dropped hidden MathML as the default because screen-reader support for
  it was fragile: VoiceOver skipped it **[O]**
  (<https://github.com/mathjax/MathJax-docs/blob/HEAD/upgrading/whats-new-4.0/explorer.rst>).
- **KaTeX** emits HTML plus MathML by default **[O]**
  (<https://github.com/KaTeX/KaTeX/blob/main/docs/options.md>). Inference: MathJax's warning about hidden
  MathML applies to it too.
- **NVDA** reads MathML in Firefox and Chrome through MathCAT **[O]**
  (<https://github.com/nvaccess/nvda/blob/HEAD/user_docs/en/userGuide.md>). JAWS also uses MathCAT **[O]**
  (<https://github.com/daisy/MathCAT>). VoiceOver and TalkBack with visible MathML: **unverified**.

### Browser MathML

- Supported in Chrome from 109, Firefox from 4 and Safari from 5.1 **[O]**
  (<https://github.com/mdn/browser-compat-data/blob/main/mathml/elements/math.json>).
- MathML Core is a W3C Candidate Recommendation Snapshot of 24 June 2025 **[O]**
  (<https://www.w3.org/TR/mathml-core/>).
- Temml warns of Chromium rendering bugs with system fonts and suggests Latin Modern, a 380 KB file **[O]**
  (README in <https://registry.npmjs.org/temml>).

### Offline and mobile

- Flutter fetches fallback fonts from `https://fonts.gstatic.com/s/` when bundled fonts lack a glyph. The
  setting `fontFallbackBaseUrl` changes that **[O]**
  (<https://docs.flutter.dev/platform-integration/web/initialization>).
- Flutter no longer ships a caching service worker by default. Offline use needs your own **[O]**
  (<https://docs.flutter.dev/platform-integration/web/faq>).
- `flutter_math_fork` carries its own fonts, so formulas need no network once the app has loaded (inference).
- Mobile speed: **not measured** for any option.

## Lean code

### Fonts are the real problem

I read each font's character map and compared it with the 1,264 non-ASCII characters in Lean's official
input table **[M]**
(<https://github.com/leanprover/vscode-lean4/blob/HEAD/lean4-unicode-input/src/abbreviations.json>).

| Font | Missing of 1,264 | Examples missing |
|---|---|---|
| Roboto | 1,023 | Quantifiers, arrows, blackboard bold |
| Roboto Mono | 1,058 | Quantifiers, arrows, subscripts |
| JetBrains Mono | 981 | Blackboard-bold Z, Q, R and C; turnstile; norm bars |
| Noto Sans Math | 379 | Superscripts and subscripts; not monospaced |
| **JuliaMono** | **9** | None of the common ones I listed |

- Font sources: <https://github.com/google/fonts> and <https://github.com/cormullion/juliamono>.
- Inference: nothing named `monospace` is bundled, so Lean symbols probably come from Google's servers at
  run time. That would mean a flash of missing glyphs, misaligned columns, a third-party request and
  failure offline.
- JuliaMono Regular is 3.3 MB as TTF and 1.0 MB as WOFF2 **[M]**, so make a subset. Its licence is the SIL
  Open Font License with a Reserved Font Name **[O]**
  (<https://github.com/cormullion/juliamono/blob/HEAD/LICENSE>). Inference: a subset is a modified version
  and needs a different font name.

### Highlighting

| Tool | Fit |
|---|---|
| TextMate grammar from the official VS Code extension **[O]** (<https://github.com/leanprover/vscode-lean4/blob/HEAD/vscode-lean4/syntaxes/lean4.json>) | The reference grammar. Regex-based, so approximate |
| Shiki 4.6.1, MIT, ships a Lean grammar **[O]** (<https://registry.npmjs.org/shiki>, <https://unpkg.com/@shikijs/langs@4.6.1/dist/lean.mjs>) | **Best fit:** run at build time and emit coloured spans as JSON |
| `highlightjs-lean` 1.2.0, June 2024, BSD-3-Clause **[O]** (<https://registry.npmjs.org/highlightjs-lean>) | Older; has a `sorry` style |
| `syntax_highlight` for Flutter 0.5.0, 2025-08-19 **[O]** (<https://pub.dev/packages/syntax_highlight>) | Runs in the app. Loading a custom Lean grammar: **unverified** |
| `flutter_highlight`, last release 2021 **[O]** (<https://pub.dev/packages/flutter_highlight>) | Avoid |

Only Lean itself highlights Lean exactly, because users can extend its syntax (inference). Verso takes that route.

### Lean-native publishing tools

| Tool | What it gives | State **[O]** |
|---|---|---|
| [doc-gen4](https://github.com/leanprover/doc-gen4) | API pages for a library. Also documents Lean, Std and Lake, and needs a web server **[O]** | Active (Dec 2026), Apache-2.0 |
| [Verso](https://github.com/leanprover/verso) | Documents written in Lean, with accurate highlighting **[O]** | Active (Dec 2026), Apache-2.0 |
| [Verso Blueprint](https://github.com/leanprover/verso-blueprint) | Exposition linked to Lean declarations, with progress tracking from `sorry`, dependency graph and HTML output **[O]** | Active (Dec 2026); licence unverified |
| [leanblueprint](https://github.com/PatrickMassot/leanblueprint) | The established LaTeX (plasTeX) blueprint **[O]** | Last commit Dec 2025, Apache-2.0 |
| [Alectryon](https://github.com/cpitclaudel/alectryon) | Proof states beside each step. Lean 4 needs LeanInk **[O]** | Last commit June 2026, MIT-style |
| [LeanInk](https://github.com/leanprover/LeanInk) | The data source for Alectryon | Last commit July 2024. Lean 4.37 support: **unverified**, doubtful |
| [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4) | Interactive user-interface components for Lean's editor view **[O]** | Active (Dec 2026), Apache-2.0. Not a website tool by itself (inference) |

Verso Blueprint's progress tracking overlaps with this board. Its toolchain is v4.37.0-rc2 **[O]**
(<https://github.com/leanprover/verso-blueprint/blob/HEAD/lean-toolchain>), close to this repo's v4.37.1.

## Recommendation

**Keep `flutter_math_fork`, but only behind one `MathView` widget, and add what it lacks around it.**

1. **Wrap it.** Every formula goes through `MathView(latex, spoken)`. A later change of renderer then touches
   one file.
2. **Check every formula in tests.** Parse each `latex` value with the package's own parser and fail on error,
   so nobody meets the raw-LaTeX fallback.
3. **Speak it.** Add a `spoken` sentence per problem, put it in a `Semantics` label, and call
   `ensureSemantics()` on web. Six sentences are easy to write by hand.
4. **Copy it.** Add a "Copy LaTeX" button rather than rely on experimental selection.
5. **Bundle a renamed JuliaMono subset** for Lean code. I expect visitors to notice this change most.
6. **Highlight at build time** with Shiki's Lean grammar, stored as spans in the generated JSON.

**Why (inference from the evidence above).**

- The formulas are few and short, so wider TeX coverage buys little today.
- HTML views add sizing, scrolling and testing work, and Flutter's documentation advises against them when a
  Flutter equivalent exists.
- The real gaps are speech, copying and fonts. All three can be fixed without changing the renderer.

**Change to pre-rendered MathML (Temml at build time, one HTML view per page) if** the package fails to build
on a Flutter upgrade, a needed formula does not parse, or users ask to explore formulas by screen reader.
It is the smallest download and needs no JavaScript maths library at run time.

**For long explanations,** publish a separate Verso Blueprint site and link to it. Do not rebuild that inside
Flutter.

## Not verified

- How any option looks, performs or speaks on a real browser or phone.
- VoiceOver and TalkBack with visible MathML.
- Whether the six formulas render correctly in `flutter_math_fork` on Flutter 3.47.7.
- Whether `--no-web-resources-cdn`, used in `scripts/build-web.sh`, also affects fallback fonts.

**Hosts the proxy blocked** (connection reset): katex.org, docs.mathjax.org, mathjax.org, caniuse.com,
cdn.jsdelivr.net, webkit.org, web.archive.org, lean-lang.org. I used their GitHub and npm sources instead.

## See also

- `research/lean/millennium-formalisation-status.md`
