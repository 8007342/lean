# Films

How we make films for lean.tlatoani.net. The operator decided on 27 December 2026: the films are made in Blender, they follow the practice of large studios, and they are small enough for telephones.
The first one is `lean/art/conway-soldiers/film/`.

## What the studios do

- **Pixar does not make its films with Blender.** It uses its own program, Presto ([Pixar](https://renderman.pixar.com/stories/pixars-usd-pipeline)). Disney also names Presto
  ([Disney](https://disneyanimation.com/process/technical-direction/)). *Flow* was made in Blender by a small team, and the Blender Studio publishes its whole [way of working](https://studio.blender.org/tools/).
- What we take from them is the order of the work, not the programs:
  - The timing is settled in a rough film, before anything is made beautiful ([Catmull on Pixar](https://hbr.org/2008/09/how-pixar-fosters-collective-creativity)).
  - Unfinished work is shown early, so there are no surprises at the end (the same article).
  - First the poses, then the smooth motion ([Blender Studio](https://studio.blender.org/tools/artist-guide/shot-production/animation)).
  - Things and films are separate files, and the number of pictures a second is fixed.

## Our steps

| Step | What is made | It goes on only if |
|---|---|---|
| 1. List | what happens, read from the Lean file or from the figure of the page | the program has checked each step |
| 2. `--check` | the scene and all keys | the counts are right in **every** picture, taken from the scene itself; a film with a mistake is refused |
| 3. `--proof` | a small film of every second picture | one understands it without words, at the width of a telephone |
| 4. `--frames A B` | the final pictures; several programs share the work | no picture is missing |
| 5. `film_encode.py` | two films, poster, last picture, `figure.html` | the size is right, and the picture at every stop is like the rendered one |
| 6. Review | the figure in a browser | the reviewer has seen it, **before** the next film is begun |

## Rules for the motion

24 pictures a second. The numbers marked * are our own choice; the sources give only the principle.

- **One thing at a time.** While a counted thing moves, nothing else moves. The two friends blink and look round only in the rests.
- **Show it first.** A light ring marks what will move (6 pictures *). The thing crouches, jumps in an arc (10 *), and settles (6 *). Nothing important is shorter than 4 pictures.
- **Cause before effect.** The peg that was jumped over leaves only when the other one has landed.
- **The volume stays the same** when a thing is pressed flat or stretched, and never more than about a fifth *.
- **About one second for a step,** then a short stop. After 3 to 6 steps a longer rest *.
- **The camera stands still.** No zoom, no turning round the scene: this makes some people ill, and a moving camera makes the file three times as large.
- **What is taken away stays in sight,** in a tray, so that one can count it at the end.
- Glass and stone do not bend: only soft things are pressed flat.
- **No flashing.** Never more than three flashes in a second.
- **A loop is honest.** The last picture leads to the first without a jump. A game that has ended does not start again by itself: it stops.
- **If only before and after matter, take still pictures.** Film is for *how* it changes. Studies find that many advantages of animation go away when a still picture tells the same
  ([Tversky and others, 2002](https://hci.stanford.edu/courses/cs448b/papers/Tversky_AnimationFacilitate_IJHCS02.pdf)); steps that the reader starts help.

Sources: [Lasseter 1987](https://www.cs.cmu.edu/afs/cs/academic/class/15462-f09/www/lec/Lesseter.pdf) (arcs, preparation, one idea at a time),
[Heer and Robertson 2007](https://idl.cs.washington.edu/files/2007-AnimatedTransitions-InfoVis.pdf) (about one second for a change), [WCAG 2.2](https://www.w3.org/TR/WCAG22/) (flashes, stopping, text).

## Rules for the page

- The film **never starts by itself**, and nothing of it is loaded before the reader asks for it: `preload="none"` and a poster.
- The reader can stop at every step: two buttons, `film.js`. Without the script the buttons of the browser are still there.
- For people who ask their device for less motion the buttons go from still picture to still picture, and nothing plays.
- The same things are said in words below the film.
- No sound track.
- **Our server sends whole files only, never parts of them** (it answers 200 where a player asks for a range and expects 206; tested on the live site and in the preview, 27 December 2026).
  Without parts one cannot jump in a film, and Safari may refuse to play it. So `film.js` fetches the whole film after the first click and plays it from memory. This is one more reason
  to keep films small. Test every film on the preview, never as a file on the disk: from the disk the buttons work even without this.

## Rules for the files

- One size, 960 pixels wide. Two files: AV1 first, and H.264 for the devices without AV1, among them older iPhones ([MDN](https://developer.mozilla.org/en-US/docs/Web/Media/Guides/Formats/Video_codecs)).
- Aim: at most 350 KB for 15 seconds, and never more than 1 MB. The first film has 30 seconds and 328 KB (AV1) or 403 KB (H.264).
- Small files come from a still camera, flat colours without grain, and few key pictures. So: Workbench, not Cycles; first single pictures, then the film.
- **A video model does not paint a film with counted things.** It cannot promise the number of pegs from one picture to the next.
- The rendered pictures are not kept in the repository; the program makes them again.
