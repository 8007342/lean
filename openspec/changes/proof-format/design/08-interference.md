# 8. Protecting the reader from interference

"Cognitive interference" here means: something on the page makes the reader mix up two things, or spend attention on something that is
not the argument. Each rule below names what it protects from. Section 8.4 says which research stands behind them and how far it was checked.

## 8.1 Between proofs

| Rule | Protects from |
|---|---|
| One theme for each theorem: place, hour, outfit, tools, object. No two themes share an object, a place, a tool or an arm attachment (7.4) | "Was the staircase the first Mertens theorem or the second?" |
| A thing means one thing on the whole site (stones are whole numbers, water is a flow, …: 7.3) | Learning a sign on one page and being fooled by it on the next |
| A picture never shows another theorem's example | Remembering the wrong statement |
| A family shares a world; the theorems in it differ in everything else | Losing the field ("this is one of the flow theorems") while keeping the theorem |
| The two friends never change | Wondering whether a new character means something |
| A person sorts shuffled thumbnails to their pages before a family is released (7.4) | Our own belief that the themes differ |

## 8.2 Inside a page

| Rule | Protects from |
|---|---|
| The parts of a step always come in the same order (2.2) | Searching for where the Lean is this time |
| What belongs together is side by side or directly under each other: words and Lean in a pair, a warning under its Lean, a caption under its picture | Holding one in mind while looking for the other (split attention) |
| Marks: at most three in a pair; the same letter, the same line style, the same tint on both sides | Matching by counting words |
| At most three new Lean ideas at a station; each is marked "new" | Meeting ten signs at once |
| A worked example with numbers before the general sentence | Reading symbols with nothing to hold |
| One picture carries one idea; at most one rendered picture and one loop in a step | Pictures that compete |
| Rendered art never stands between a formula and its Lean, and never carries the argument | A pretty picture that pulls attention off the step (6.1) |
| Nothing moves until the reader starts it. Nothing blinks. No count-down, no badge, no confetti | Motion at the edge of the eye while reading |
| One accent colour for a theorem; meaning is carried by a fixed, small set: green checked, yellow easy to miss, red changes the meaning, a, b, c | Guessing what a colour means |
| Two levels of step links, no more (2.5) | A map that is harder than the proof |
| Popups open on a press, not on hover; a pinned one does not cover the text | Things appearing under the pointer |
| The view bar changes arrangement only. No setting hides something that a person must check | Two readers of one address who see different claims |
| Depth is folded, not removed: a beginner sees words, picture, numbers; "Open all" gives the expert everything | Help for beginners that slows experts, and detail for experts that drowns beginners |
| Words are used as in `lean/human/common.json`; one word for one thing ("claim", "statement", "step", "station") | A second name for the same thing |

## 8.3 Between the site and the truth

| Rule | Protects from |
|---|---|
| Lean on the page is cut from the real files; marks name pieces of it; the build stops when a piece is gone | An explanation of code that no longer exists |
| Numbers in pictures and examples are computed or checked by the build | A wrong example that is remembered better than the right theorem |
| "Must be true" for every rendered picture; a metaphor says where it stops (6.4) | A picture that proves more than the theorem |
| Landmarks use only the words of `lean/programme.json` for the state of a problem | A hint that a famous problem was settled here |
| "Checked by the Lean kernel" is never shown on something that only a person can check | Trust in the wrong thing |

## 8.4 The research behind this, and how far it was checked

On 2026-12-27 the following references were checked **on Wikipedia's articles on cognitive load, the split-attention effect, the
worked-example effect, the expertise reversal effect and seductive details, and on the W3C's pages. The papers themselves were not
opened.** So they are given as where an idea is said to come from, and nothing on the site may quote them as read.

| Idea used here | Reference as given there |
|---|---|
| Keep related sources together in space (split attention) | Chandler and Sweller, *Cognition and Instruction* 8(4), 1991, 293–332; Chandler and Sweller, *British Journal of Educational Psychology* 62(2), 1992, 233–246; Tarmizi and Sweller, *Journal of Educational Psychology* 80(4), 1988, 424–436 |
| Worked examples help beginners | Sweller and Cooper, *Cognition and Instruction* 2(1), 1985, 59–89 |
| Help for beginners can hinder experts (expertise reversal) | Kalyuga, Ayres, Chandler and Sweller, *Educational Psychologist* 38(1), 2003, 23–31 |
| Interesting but irrelevant additions harm learning (seductive details) | Garner, Gillingham and White, *Cognition and Instruction* 6(1), 1989, 41–57; Harp and Mayer, *Journal of Educational Psychology* 90(3), 1998, 414–434 |
| Moving content needs a way to pause, stop or hide it | WCAG 2.2, success criterion 2.2.2 (level A) |
| No more than three flashes in a second | WCAG 2.2, success criterion 2.3.1 (level A) |

Mayer's principles of multimedia learning are often named for such rules. They could not be checked on that day (the pages were not
reachable), so this design does not cite them.

**What follows honestly from this:** these studies were mostly made with school and university material, not with formal proofs on a
web page. They are reasons to try a rule, not proof that it works here. The seductive-details work is a warning against this very
project's wish for pretty art. That is why art is kept out of the argument (6.1), and why section 8.5 asks for a test with people.

## 8.5 A test with people

Before the format is applied to all families, at the end of the pilot (tasks, phase 2): five people who have not seen the site read
the pilot page, each alone, thinking aloud, on their own device. Afterwards each is asked, without the page: what does the theorem
say; what is the idea of the proof; what does `∃` mean; which picture belonged to it. What they mixed up is written down in
`plan/proof-format-readers.md` without names, and the format is changed before phase 3. Only people count for this test.
