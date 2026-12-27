# 3. One and two columns

## 3.1 Three layouts compared

**A. Story | Record.** The whole story on the left, the whole record on the right, each scrolling by itself. (The plan of `proof-shows`.)

```
| words of step 1          | Lean of step 1 |
| picture                  | Lean of step 2 |
| words of step 2          | Lean of step 3 |   two scroll bars; the eye must find its partner
| words of step 3 …        | …              |
```

**B. Paired rows.** One scroll. A step is a stack of rows. A row is a pair: the human side left, the Lean that says the same thing right.
What has no partner takes the full width.

```
| Step 2 of 7 · title · in one sentence                      |  full width
| picture, with numbers            (reading width)           |  full width, text kept to 46rem
| In words: [a] … [b] …      | In Lean: … [a] … [b] …        |  a pair, tops aligned
|   formula, LaTeX source ▸  |   Read it piece by piece ▸    |
|                            |   (!) Easy to miss            |
| [art or loop]                                              |  full width
| This step uses … · Report a problem · Back / Next          |  full width
```

**C. A Lean rail.** The words scroll on the left. On the right one panel stays in place and shows the Lean of whatever step is in view.

```
| words of step 1 |                 |
| picture         |  Lean of the    |   the panel changes under the reader's eyes
| words of step 2 |  step in view   |
```

| | A Story / Record | **B Paired rows** | C Lean rail |
|---|---|---|---|
| Matching blocks side by side | Only if both sides have the same height, which they never have | **Yes, by construction** | Only one block at a time |
| One scroll bar | No | **Yes** | Yes |
| Without a script | Yes | **Yes** | No: the rail must follow the scroll |
| Print | Two long columns that do not match | **Rows print as rows** | The rail cannot print |
| Phone | A switch between two pages | **The same rows, stacked** | No room |
| Marks a, b, c across the gap | Far apart | **On one line of sight** | Near |
| Something moves that the reader did not move | No | **No** | Yes |

**Chosen: B.** One addition taken from C: inside a pair, when the left cell is taller than the right one, the right cell is sticky below
the top bar, so the Lean stays in sight while the words beside it are read. It is plain CSS (`position: sticky`) and nothing changes its content.

## 3.2 What stands where

| Left: "In words" / "In mathematics" | Right: "In Lean" |
|---|---|
| The sentence with marks, the display formula | The declaration with the same marks |
| LaTeX source (closed) | Read it piece by piece (2.2, part 7) |
| The explanation, where it is about the marked pieces | Easy to miss, for these very pieces |
| | The Lean proof (closed), definitions it uses |

Full width, between the pairs, text kept to the reading width of 46rem: the head, the sentence, the picture, the example, an
explanation that is not about a mark, art, a loop, uses, the foot. **A picture is never squeezed into a half column** unless it is a
picture of the marked pieces themselves.

A step may have more than one pair (a long statement, shown in two pieces). A pair has at most three marks.

## 3.3 Widths

The space that counts is the width of `main`, after the menu (`--side`) and the pinned definitions (`--dock`) have taken theirs. Use a
container query on `main`, not a media query on the window.

| Width of `main` | Columns | The toggle |
|---|---|---|
| under 48rem (a phone upright; a narrow window) | One. Left cell first, then the right cell | Not shown |
| 48rem to 64rem (a phone or small tablet in landscape, half a desktop window) | One by default. Two if chosen | Shown |
| 64rem and more | **Two by default** | Shown |

- In two columns `main` may grow to 76rem. Text outside pairs keeps 46rem.
- Each column needs at least 22rem. If the pinned panel opens and leaves less, the page falls back to one column while it is open.
  The stored choice is not changed by that.
- Landscape is not asked for by name: a phone on its side simply has more than 48rem and gets the toggle.
- Lean in a pair wraps (`white-space: pre-wrap`), with a hanging indent for wrapped lines, so that it never scrolls sideways.

## 3.4 The toggle

- A group of two buttons, "One" and "Two", labelled "Columns", in the view bar at the top of the page, with `aria-pressed`.
  It is in the page, not in the sticky bar: it is used rarely.
- **Default:** by width, as in 3.3. **Remembered:** the reader's choice, in this browser (`pf.cols`), for all theorem pages. "One" on a
  wide screen is respected. "Two" on a screen that is too narrow gives one column, and two again when there is room.
- A shared link looks the same for everybody at the same width, except for this one choice. That is the price of the toggle, and it
  changes the arrangement only, never what is shown.
- Without a script: one column below 64rem, two from 64rem (a container query does it), and no toggle.

## 3.5 Human Needed in two columns

The cards of `/human-needed/<id>/answer/…` get the same pair: "In mathematics" left, "In Lean" right, from 64rem, with the question and
the three buttons at full width below. Nothing else about them changes. This is the last phase and can be left out.
