# 7. Themes

**The data is the authority: `data/art-inventory.json`** (schema beside it). The tables in 7.6 and 7.7 are written from it by a
script and are here for reading. Where they differ, the JSON is right.

## 7.1 Why themes

A reader who has read three proofs must be able to tell them apart afterwards, and a reader inside one proof must never wonder whether
a picture belongs to another. So each theorem has one small world of its own: **the same place, the same hour, the same outfit, the
same tools, the same object that carries the idea**, in every picture and every animation of that page. And no two theorems share them.
Tlatoāni and Mācron are the same two friends everywhere. That is what lets the reader see what changed.

## 7.2 What a theme is

| Field | Meaning | Rule |
|---|---|---|
| `world` | One of 12 parts of the garden (7.5). A family of theorems shares a world | The world says "which field of mathematics" |
| `place` | The exact spot inside the world | Unique among all themes |
| `time`, `light` | Hour, season, weather | Fixed for every picture of the theme |
| `colours` | Three named colours | They agree with the two accents of the theorem in `lean/themes.json`. Accents repeat between theorems there, so **colour alone never tells themes apart** |
| `tlatoani.wears`, `.holds` | The canon tunic, plus one accessory; one tool | The tool is unique among all themes |
| `macron.arm`, `.does` | One attachment on the right arm; what Mācron does | The attachment is unique among all themes |
| `together` | How the two act together | One of them does, the other checks or asks. Never a teacher and a pupil: they find out together |
| `metaphor` | What stands for what, in one to three sentences | It names the mathematical thing for each object |
| `may` | The objects that may appear | Nothing else is added by a prompt |
| `mayNot` | What must not appear, with the theme that owns it | Includes what would say more than the theorem |
| `neighbours` | The three themes most easily mixed up with this one | The test of 7.4 looks at these first |
| `signature` | Six short words: `world`, `place`, `time`, `object`, `tlatoani`, `macron` | For the test of distance |
| `items` | Every picture and animation: `id`, `kind`, `status`, `where`, `scene`, `purpose`, `mustBeTrue` | 6.2, 6.4 |
| `stepPictures` | For a theorem: steps, steps with a small graph today, missing | Counted from `lean/explain/` |
| `coming` | The theorem is not yet on the board | 1.9 |

## 7.3 What is the same on every page

The **vocabulary** (in the JSON under `vocabulary`): a few things mean the same wherever they appear, and a theme may use them only so.

| Thing | Always means |
|---|---|
| about | Things that mean the same on every page. A theme may use them only with this meaning. |
| stones in a row | the whole numbers, in order |
| something that glows gold | a prime, or what a prime brings |
| water, or what moves like it | a flow |
| a rope, a rail, a rim or a painted band | a bound |
| running out of the picture | for ever, or without end |
| a tray, a box or a basket | a set |
| a cloth over something | the theorem says nothing about this |
| teal arrows | directions and steps, as in the canon of the characters |
| a sandglass | a time that the proof vouches for |

Also the same everywhere: the two friends and their canon; the frame of a picture; where art stands on a page (the hero at the top,
a scene after the picture and the example of its step); that art has no text; that a caption says first what is seen and then what it means.

## 7.4 The rule of distance, and how to test it

**Rule.** Two themes are far enough apart when a person who sees one small picture of each, without a caption, can say which page each
belongs to after having seen each page once.

**By machine** (`scripts/proof-format.test.mjs`, on the JSON):

1. No two themes have the same `signature.object`, the same `signature.place`, the same `signature.tlatoani` or the same `signature.macron`.
2. Any two themes differ in at least **four** of the six signature slots. Two themes in one world therefore differ in everything but the world and, at most, the time.
3. Every `neighbours` entry names a theme that exists, and every theme has three.
4. Every `mayNot` entry that names another theme's object names it with that theme's id.
5. A new theme passes 1 to 4 before any picture of it is made.

On 2026-12-28 the 75 themes pass rules 1, 2 and 3 (the nearest pair differs in exactly four slots), checked with `jq` on the JSON.

**By a person**, once for each family when its pictures are chosen, and written down in `lean/art/distance-checks.json`
(date, who, pictures, result): the chooser page shows the chosen pictures of the family and of all `neighbours` as thumbnails of
200 pixels, shuffled, without names. A person who was not the prompt writer sorts them to their pages. **Every picture must be sorted
right.** A picture that is sorted wrong is made again with a stronger difference, or the theme is changed. Only a person counts here.

**Two remakes follow from this rule today**: the hero of `mertens-second` (a second stone staircase, too near to `mertens-first`) and
of `ns-ladyzhenskaya` (sand on the same bench as `ns-sobolev-six`). Whether the 17 other heroes from the older pipeline are painted
again in the quality of the new one is decision D2.

## 7.5 The twelve worlds

| World | What it is | Themes |
|---|---|---|
| `gate` | The garden gate and what lies just outside it. The guided path and its first station. | example-exists-prime-ge, journey |
| `bench` | The benches and the pond of the greenhouse. The five Erdős pages. | erdos-1084-easy-upper-d2, anning-erdos, erdos-835, erdos-889-v0-gt-1, erdos-269-infinite |
| `courtyard` | The paved courtyard. Combinatorics, geometry and games. | loomis-whitney, mathlib-sperner, hidden-orchard-squares, lattice-polygons, bar-tiling, conway-soldiers, fibonacci-nim, kings, knight-tour, l-tiles, peg-solitaire, lights-out, bricks, dominoes |
| `hillside` | The garden hill. Bonse and the number 30, prime values of polynomials, Mertens’ three theorems, and Pólya–Vinogradov. | bonse, prime-polynomial, mertens-first, mertens-second, mertens-third, polya-vinogradov |
| `wall` | The far end of the garden: the tall wall, the lamp pole, the long flower bed. The zeta function. | zeta-zeros-near-height, zeta-zero-free-region, zeta-classical-zero-free |
| `grounds` | The quiet grounds: sand and still water. Inequalities and analysis. | ns-square-blowup, ns-ladyzhenskaya, ns-sobolev-six, liouville-space, smooth-extension |
| `water` | The water workshop, its stream, its roof and its winter. The Navier–Stokes pages. | ns-scaling, ns-energy-cancellation, ns-periodic-uniqueness, ns-enstrophy-plane, ns-plane-global, ns-space-short-time, ns-space-continuation, ns-space-spin, ns-space-slow, ns-comes-to-rest, ns-space-trouble-early, ns-space-certificate, ns-plane-max-spin, ns-film-backwards, ns-friction-arrow, ns-start-decides, ns-spin-grows-smooth, ns-mirror-walls, ns-plane-frictionless, ns-space-frictionless-short, ns-clay-definitions, ns-space-helicity, ns-plane-friction-to-zero, ns-space-friction-to-zero, ns-space-same-height |
| `workshop` | The old workshop of wood and brass. Fermat’s equations. | fermat-right-triangle, schur-fermat-mod-p |
| `post-room` | The post room of the greenhouse. Computation. | p-in-np, reduction-to-p, reduction-to-np, np-union, np-complete-fast, sat-in-np |
| `greenhouse` | The main greenhouse. Pages about the site itself. | home, human-needed, findings, graph, centilean |
| `study` | The greenhouse study. Fermat’s margin. | fermat-margin |
| `lookout` | The lookout at the edge of the garden. The Millennium problems, which lie outside it. | millennium |

## 7.6 The themes, one line each

| Theme | Place and time | Tlatoāni holds | Mācron’s arm | The object that carries the idea | Not to be confused with |
|---|---|---|---|---|---|
| example-exists-prime-ge | A path of stepping stones across a meadow, outside the garden gate, running over the horizon. (dusk) | One white marker pebble: the number that the reader picks. | A small lamp on the right arm, lit cyan. | glowing-stones | erdos-889-v0-gt-1, smooth-extension, mertens-first |
| ns-square-blowup | The potting corner at the edge of the quiet grounds: one pot, one tall wooden pole, a brick wall. (morning) | A notched measuring stick without digits. | A tiny watering can. | racing-vine | mertens-second, zeta-classical-zero-free, ns-space-short-time |
| bonse | The open hilltop with a row of paired stone piles, seen from the side. (clear-after-rain) | A string with seven golden beads. | A small padded stone cradle. | paired-stone-piles | mertens-first, prime-polynomial, erdos-269-infinite |
| prime-polynomial | A straight lane with a line of milestones over the back of the hill, between low hedges. (windy-forenoon) | A pacing rope with one knot for each step. | A paint brush with a wide flat head. | milestones-with-a-returning-stripe | bonse, example-exists-prime-ge, polya-vinogradov |
| mertens-first | A straight stone staircase up the garden hill, seen from the side. (morning) | A knotted cord, to compare step and rail. | A stick of chalk. | stair-and-rail | mertens-second, mertens-third, fermat-margin |
| mertens-second | A zigzag footpath up the same hill, further along, with a bench at every turn. The top is in haze. (golden-hour) | The walking staff, with a ribbon tied on for every turn passed. | A small flag on a stick. | path-with-flags | mertens-first, ns-square-blowup, ns-space-slow |
| mertens-third | The sieve shed at the foot of the hill: a workbench under a tiled roof, open to the garden. (noon) | A wooden scoop. | A round hand sieve. | sieves-and-jars | erdos-835, erdos-889-v0-gt-1, mertens-first |
| polya-vinogradov | The round threshing floor on a terrace of the hill: a flat circle of packed earth with a rim of rope. (afternoon) | A flat direction dial with marks and no letters. | A gripper that carries one wooden arrow. | arrow-walk | schur-fermat-mod-p, ns-space-spin, ns-clay-definitions |
| zeta-zeros-near-height | The foot of a very tall lamp pole at the end of the garden. The pole runs out of the top of the picture. (blue-hour) | A light teal wooden frame, like an empty window. | A lamplighter’s hook. | lamps-in-a-frame | liouville-space, zeta-classical-zero-free, zeta-zero-free-region |
| zeta-zero-free-region | A long flower bed that runs straight to the horizon, with a strip of bare raked earth along its right edge. (dawn-mist) | A garden line: a cord stretched between two pegs. | A narrow edging trowel. | bare-strip-on-the-ground | zeta-classical-zero-free, zeta-zeros-near-height, smooth-extension |
| zeta-classical-zero-free | The old garden wall: very tall, full of leaves and white flowers, with a bare strip of stone up its right side. (golden-hour) | A long bamboo pointing cane. | Small pruning shears. | bare-strip-on-the-wall | zeta-zero-free-region, zeta-zeros-near-height, ns-square-blowup |
| ns-scaling | The potter’s table in the water workshop: two painted plates, brushes, a bowl of white glaze. (afternoon) | A round magnifying lens on a handle. | A pair of dividers. | two-spiral-plates | ns-enstrophy-plane, ns-space-spin, erdos-1084-easy-upper-d2 |
| ns-energy-cancellation | The garden stream, where it runs slow and wide between two grassy banks. (morning) | A small hanging balance with two pans. | A short paddle. | petal-patches | erdos-889-v0-gt-1, ns-space-continuation, ns-plane-global |
| ns-periodic-uniqueness | The marble-run bench in the water workshop: two wooden boards with the same winding groove. (noon) | Both boards, one in each hand, side by side. | Fine tongs. | twin-groove-boards | smooth-extension, p-in-np, ns-clay-definitions |
| ns-enstrophy-plane | A round, shallow tiled basin in the water garden, no deeper than a finger. (overcast) | A handful of small yellow leaves, dropped one by one to show the turning. | A tiny floating paddle wheel on a string. | fading-whirl | ns-space-spin, ns-scaling, ns-plane-global |
| ns-plane-global | The long wave tray on trestles in the water workshop: a flat tray of water, as long as the bench. (golden-hour) | A wooden comb with wide and narrow teeth, used to start the ripples, now at rest. | A cork boat on a short rod. | calming-ripples | liouville-space, ns-plane-frictionless, ns-space-short-time |
| ns-space-short-time | A deep glass tank on the workshop bench, full of clear water, with a sandglass beside it. (morning) | A sandglass, just turned. | A glass dropper. | dye-and-sandglass | ns-space-frictionless-short, ns-space-continuation, ns-plane-global |
| ns-space-continuation | The mill channel: a narrow stone channel with a wooden sluice gate and a level mark on the wall. (afternoon) | A level staff with one painted band. | A crank handle. | sluice-and-level-band | ns-energy-cancellation, ns-space-short-time, smooth-extension |
| ns-space-spin | The roof terrace above the water workshop, with three pinwheels on a rail and wide sky. (before-rain) | A ribbon on a stick, which shows the wind. | A small pinwheel of its own. | three-pinwheels | ns-enstrophy-plane, ns-scaling, polya-vinogradov |
| ns-space-slow | The kitchen shelf of the workshop: a jar of honey, a wooden dipper, a small oil lamp. (lamp-evening) | A wooden honey dipper. | A tiny spoon. | honey-jar | fermat-margin, ns-space-short-time, p-in-np |
| ns-comes-to-rest | The long glass corridor of the water workshop, with rails in the floor for a small tea trolley. (late-afternoon) | A long wooden stirring stick, just lifted out of the tea. | A little brass metronome. | tea-glass-on-a-trolley | ns-enstrophy-plane, ns-space-slow, ns-plane-global |
| ns-space-trouble-early | A long straight canal behind the water workshop, with mist over its first stretch. (clearing-morning) | A long boat pole, laid across the knees and not in use. | A small bell. | striped-post-at-the-edge-of-mist | ns-space-continuation, ns-comes-to-rest, liouville-space |
| ns-space-certificate | A long tiled trough on the terrace of the water workshop, with a brass rail above the water. (blue-hour) | The cord that draws the lamp along the rail. | A wire hoop on a handle. | lamp-on-a-rail-and-paper-boat | ns-space-trouble-early, ns-plane-friction-to-zero, ns-space-slow |
| ns-plane-max-spin | A shallow warm pool in the bath house, with a floor of small square tiles. (snowy-noon) | A slate with one chalk line: the highest reading so far. | A long thermometer. | warm-patch-in-a-pool | ns-enstrophy-plane, ns-space-spin, ns-plane-global |
| ns-film-backwards | A dark room beside the bath house, with a white wall and a lantern that throws pictures on it. (film-night) | A strip of film against the light, with three pictures on it. | A small crank. | film-strip-and-lantern | ns-comes-to-rest, ns-plane-frictionless, ns-space-helicity |
| ns-friction-arrow | A bare hill top with a row of windsocks, above the bath house. (steady-wind-day) | A closed film can under one arm. | A small wind vane. | row-of-windsocks | ns-film-backwards, ns-comes-to-rest, ns-plane-max-spin |
| ns-start-decides | A small weather hut on a slope, with a wide window. (front-coming-in) | A weather map drawn on glass, against the window. | Nothing: Mācron waves with one hand. | two-glass-weather-maps | ns-periodic-uniqueness, ns-plane-frictionless, ns-friction-arrow |
| ns-spin-grows-smooth | The felt maker’s corner beside the bath house, with a long low table. (quiet-forenoon) | A striped scarf, pulled long between both hands. | A flat wooden pusher. | sliding-felt-strips | ns-plane-max-spin, ns-space-same-height, ns-space-spin |
| ns-mirror-walls | The inner court of the bath house, with one square basin sunk into the floor, seen from a gallery above. (windless-evening) | A sheet of paper folded once, with half a leaf cut out at the fold. | A small sieve full of flower petals. | two-petal-whirls | ns-space-helicity, ns-start-decides, ns-energy-cancellation |
| ns-plane-frictionless | The garden pond, frozen flat, with a smooth curling stone and curved traces on the ice. (winter-morning) | A second curling stone, by its handle. | A small ice brush. | curling-stone-on-ice | ns-space-frictionless-short, ns-plane-global, liouville-space |
| ns-space-frictionless-short | The window sill of the workshop in winter, with a snow globe on it and frost on the pane. (winter-dusk) | The snow globe, in both hands, just set down. | A padded mitten. | two-snow-globes | ns-space-short-time, ns-plane-frictionless, ns-space-slow |
| ns-clay-definitions | The tile bench of the water workshop: a wooden box with four equal compartments, and five test tiles on a tray. (noon) | A tray with five plain test tiles. | A rubber stamp without letters. | four-compartment-box | ns-periodic-uniqueness, polya-vinogradov, mathlib-sperner |
| ns-ladyzhenskaya | The raked sand garden behind the greenhouse: a flat bed of pale sand with a wooden border. (noon) | A wooden sand rake. | A small trowel. | two-mounds | ns-sobolev-six, liouville-space, erdos-1084-easy-upper-d2 |
| ns-sobolev-six | The sand bench inside the potting shed: a funnel on a tripod over a workbench. (lamp-evening) | The cord that opens the funnel. | A small teal cup. | sand-spike-and-cup | ns-ladyzhenskaya, ns-space-short-time, mertens-third |
| liouville-space | The still lake at the far end of the grounds, with a row of posts in the water and a short pier. (dawn) | A spirit level, laid on the pier rail. | A fishing float on a line. | ringed-posts | ns-plane-global, ns-plane-frictionless, zeta-zeros-near-height |
| smooth-extension | A bend of the gravel walk in the grounds, crossed by one chalk line. (afternoon) | A chalk line reel. | A small gravel roller. | walk-across-a-chalk-line | example-exists-prime-ge, ns-space-continuation, zeta-zero-free-region |
| erdos-1084-easy-upper-d2 | The pot bench in the greenhouse: a wide workbench with round terracotta pots. (sunny-morning) | A short stick exactly one pot wide: the unit. | A lifting clamp. | ring-of-pots | erdos-835, ns-scaling, ns-ladyzhenskaya |
| anning-erdos | A long gravel strip beside the greenhouse wall, where young vines are tied to pegs. (fresh-forenoon) | A measuring chain with links of equal length. | A small wooden mallet. | pegs-in-one-row | erdos-1084-easy-upper-d2, erdos-269-infinite, hidden-orchard-squares |
| erdos-835 | The ribbon table in the greenhouse: seed trays in a row and a rack of ribbon spools. (afternoon) | The rack of spools, with one peg empty. | A ribbon threader. | ribboned-seed-trays | mertens-third, mathlib-sperner, erdos-1084-easy-upper-d2 |
| erdos-889-v0-gt-1 | The greenhouse pond, crossed by a row of flat stepping stones. (noon) | A sorting tray with small compartments, one kind of seed in each. | A basket. | seeds-on-stones | example-exists-prime-ge, ns-energy-cancellation, mertens-third |
| erdos-269-infinite | The long packing table at the bright end of the greenhouse, with a row of open crates. (late-morning) | A glass jar, in which the drops of light gather. | A crate hook. | nested-crates-and-drops | mertens-third, ns-space-slow, loomis-whitney |
| loomis-whitney | A corner of the courtyard where three white boards meet: two walls and the floor. (lantern-evening) | A lantern on a pole. | A stick of charcoal. | body-and-three-shadows | erdos-269-infinite, mathlib-sperner, ns-sobolev-six |
| mathlib-sperner | The mosaic floor in the middle of the courtyard: one big triangle of small triangular tiles. (noon) | A bag with corner studs in three colours. | A spool of white thread. | three-colour-triangle | erdos-835, ns-clay-definitions, fermat-right-triangle |
| hidden-orchard-squares | The young orchard behind the courtyard gate, with thin trees in straight rows and equal gaps. (bare-branch-morning) | A long sighting cord, stretched from the eye to a tree. | A clip with small tags. | four-tagged-trees | mathlib-sperner, loomis-whitney, anning-erdos |
| lattice-polygons | The sunny corner of the courtyard where a square net of cords is stretched over the paving stones. (high-summer-noon) | A handful of short brick red rods of equal length. | A ring of small round weights. | square-of-rods-on-a-net | mathlib-sperner, loomis-whitney, hidden-orchard-squares |
| bar-tiling | A square board of paving stones, sunk a hand deep into the courtyard floor. (late-summer-evening-sun) | A tally frame with four rows of beads. | A flat lifting fork. | bars-on-a-striped-board | mathlib-sperner, lattice-polygons, erdos-835 |
| conway-soldiers | A long flower bed of square tiles at the courtyard wall, with a low rope across it. (fresh-forenoon) | A rolled plan of the tiles. | A soft two-finger gripper. | peg-army-behind-a-rope | bar-tiling, fibonacci-nim, lattice-polygons |
| fibonacci-nim | A round stone table under the walnut tree of the courtyard. (soft-day) | A small leather coin purse. | A flat wooden coin rake. | coins-in-three-groups | conway-soldiers, bar-tiling, bonse |
| kings | Four wooden posts at the edge of the courtyard lawn, with coloured ribbons tied from post to post. (windy-afternoon) | The end of a ribbon. | A small clip for ribbons. | ribbons-between-four-posts | fibonacci-nim, conway-soldiers, mathlib-sperner |
| knight-tour | Thirty-six square stone slabs by the well, six by six, under a thin layer of snow. (first-snow-morning) | A reel of violet cord. | A small hook that carries the cord over a slab. | cord-over-thirty-six-slabs | kings, bar-tiling, conway-soldiers |
| l-tiles | A small square terrace that is being paved, with a flowerpot standing on one of its squares. (late-spring-morning) | The flowerpot, and moves it to another square. | A flat clamp that lifts one slab. | l-shaped-slabs-around-a-flowerpot | bar-tiling, knight-tour, mathlib-sperner |
| peg-solitaire | The broad stone rim of the dry fountain, with a cross of small round hollows cut into it. (blue-hour) | A small drawstring pouch for the marbles that were taken away. | A small suction cup that lifts one glass marble. | glass-marbles-in-a-cross-of-hollows | conway-soldiers, fibonacci-nim, kings |
| lights-out | The long wall of the courtyard, with five rows of five small niches, and a lamp in each niche. (deep-evening) | A small tally drum with one red and one white side, and turns it over with each lamp that she counts. | A long soft finger of felt that presses one lamp. | lamps-in-five-rows-of-niches | zeta-zeros-near-height, peg-solitaire, kings |
| bricks | The shady arcade of the courtyard, with an open wooden chest on a low bench. (siesta-hour) | A folding wooden ruler, and holds it along one side of the chest. | A square wrist joint that turns a brick by exactly a quarter. | toy-bricks-in-a-flat-chest | bar-tiling, l-tiles, loomis-whitney |
| dominoes | The broad doorstep of the courtyard, with a square wooden tray on it that is painted in dark and light squares. (first-sun) | Two small bowls, one with dark and one with light pebbles. Both hold the same number. | A broad wooden spatula, as wide as the tray. | dominoes-on-a-tray-with-holes | bar-tiling, l-tiles, bricks |
| p-in-np | The sorting desk of the greenhouse post room, under a wall of pigeonholes. (lamp-evening) | A sealed envelope: the certificate. | A bead frame. | sealed-envelope-and-beads | reduction-to-p, ns-periodic-uniqueness, ns-space-slow |
| reduction-to-p | The counter for foreign letters in the greenhouse post room: two small desks side by side, joined by a slide of polished wood. (rainy-morning) | A white card with three pressed flowers on it: the question. | A brass punch. | flower-card-and-punched-strip | p-in-np, fermat-margin, erdos-835 |
| reduction-to-np | The packing end of the greenhouse post room: a cutting table with a brass length mark let into the wood. (windy-afternoon) | One end of a long paper ribbon with pressed dots on it: the certificate. | A pair of paper scissors. | ribbon-and-brass-mark | reduction-to-p, p-in-np, loomis-whitney |
| np-union | The parcel window of the greenhouse post room, with two small brass doors side by side in the wall. (starry-evening) | A small open box with two compartments. | A wax seal with two sides, one flat and one round. | two-brass-doors-and-notes | reduction-to-np, reduction-to-p, p-in-np |
| np-complete-fast | The sorting wall of the greenhouse post room: many wooden chutes come down the wall and all end above one round table. (frost-morning) | A small wooden ball that has just come down a chute. | A long wooden lever with a hook. | many-chutes-one-round-table | reduction-to-p, reduction-to-np, np-union |
| sat-in-np | The checking shelf of the greenhouse post room: a broad shelf at a window, with three small flag posts and two shallow wooden trays. (quiet-forenoon) | A narrow strip of paper with one pressed leaf on it: the list of what is true. | Nothing. | three-flags-two-token-trays | np-union, p-in-np, np-complete-fast |
| fermat-right-triangle | The carpenter’s corner of the old workshop: a bench with wooden set squares hung in order of size. (morning) | One square slate tile. | A try square. | shrinking-set-squares | fermat-margin, mathlib-sperner, schur-fermat-mod-p |
| schur-fermat-mod-p | The clock corner of the old workshop: a bench with clock faces that have marks and no digits. (lamp-evening) | Three threads, red, blue and green. | A winding key. | threaded-clock-face | polya-vinogradov, fermat-right-triangle, mathlib-sperner |
| journey | The garden gate itself, with a map table beside it: a low table on which the whole garden is laid out as a model. (early-morning) | The gate, held open. | A small signal flag. | map-table | home, example-exists-prime-ge, millennium |
| home | The main bench of the greenhouse. (sunny-day) | One small wooden block, tested with both hands. | The plain arm. | block-tower | journey, human-needed, loomis-whitney |
| human-needed | The shelf wall of the greenhouse. (soft-day) | A magnifying glass, held out to the viewer. | The plain arm. | offered-block-and-lens | home, ns-scaling, findings |
| findings | A side bench with two baskets. (day) | Nothing: compares with open hands. | The plain arm. | two-baskets | mertens-third, erdos-889-v0-gt-1, home |
| graph | The vine bench: pots in three rows. (day) | Not in the picture. | The plain arm. | pots-joined-by-vines | erdos-1084-easy-upper-d2, home, ns-square-blowup |
| centilean | The greenhouse terrace, at a chess table. (hazy-day) | Nothing: thinks. | The plain arm. | chessboard-and-fog | home, schur-fermat-mod-p, journey |
| fermat-margin | A greenhouse study with an old desk and a large book. (sunlit-afternoon) | The book with the written margins, or a sheet of parchment. | A white quill. | book-with-margins | fermat-right-triangle, schur-fermat-mod-p, ns-space-slow |
| millennium | The lookout at the edge of the garden: a low wall, a brass telescope on a stand, and far landmarks beyond the garden. (clear-late-afternoon) | The telescope, or a hand shading the eyes. | A small spyglass. | telescope-and-far-landmark | journey, zeta-zeros-near-height, p-in-np |
| ns-space-helicity | The mirror alcove of the water workshop in winter: two tall glass cylinders, one on each side of a standing mirror. (winter-noon) | A hand mirror, held beside one cylinder. | A ribbon wand. | corkscrew-and-mirror-image | ns-space-spin, ns-space-frictionless-short, ns-scaling |
| ns-plane-friction-to-zero | The long trial table of the water workshop: three flat trays side by side, with thick syrup, thin oil, and a bare polished glass plate. (winter-afternoon) | A sheet of tracing paper, to lay one trace over another. | A small oil can. | three-traces-on-trays | ns-plane-frictionless, ns-space-friction-to-zero, ns-space-slow |
| ns-space-friction-to-zero | A rack of three deep glass jars by the frosted window of the water workshop. (frost-morning) | The rack, turned so that the three jars can be compared. | A thinning pipette. | three-dye-jars | ns-plane-friction-to-zero, ns-space-short-time, ns-space-frictionless-short |
| ns-space-same-height | The rain pillar in the yard of the water workshop: a tall glass column built of equal clear rings, one on another. (rain-afternoon) | A plumb line, hung beside the column. | A little ladder hook. | column-of-equal-rings | zeta-zeros-near-height, ns-plane-global, ns-space-short-time |

The metaphor, what may and may not appear, and how the two act together are in the JSON for each theme, in full sentences.

## 7.7 What exists and what is missing

| Kind | Exists | To remake | Missing |
|---|---|---|---|
| hero | 30 | 2 | 55 |
| loop | 0 | 0 | 12 |
| motion | 0 | 0 | 68 |
| scene | 0 | 0 | 84 |
| station | 0 | 0 | 8 |

Rendered pictures missing: 147. Loops missing: 12. Stepped pictures missing: 68. Small step graphs missing on the 67 pages of the board: 262 of 409 steps.

**Theorem pages without any rendered art today** (their hero is missing):

46: bar-tiling, conway-soldiers, fibonacci-nim, kings, knight-tour, l-tiles, peg-solitaire, lights-out, bricks, dominoes, bonse, prime-polynomial, zeta-zero-free-region, ns-enstrophy-plane, ns-plane-global, ns-space-short-time, ns-space-continuation, ns-space-spin, ns-space-slow, ns-comes-to-rest, ns-space-trouble-early, ns-space-certificate, ns-plane-max-spin, ns-film-backwards, ns-friction-arrow, ns-start-decides, ns-spin-grows-smooth, ns-mirror-walls, ns-plane-frictionless, ns-space-frictionless-short, anning-erdos, mathlib-sperner, hidden-orchard-squares, lattice-polygons, p-in-np, fermat-right-triangle, schur-fermat-mod-p, ns-space-helicity, ns-plane-friction-to-zero, ns-space-friction-to-zero, ns-space-same-height, reduction-to-p, reduction-to-np, np-union, np-complete-fast, sat-in-np.

**Every item**, by theme. `E` exists (hq: the present pipeline; old: before it), `R` remake, `M` missing.

| Theme | Item | Kind | State | Where | What it is for |
|---|---|---|---|---|---|
| example-exists-prime-ge | hero | hero | E hq | top | The whole claim in one look: there is always one more. |
| example-exists-prime-ge | scene-1 | scene | M | the claim | The words “for every n”: somebody else chooses the stone, and any stone may be chosen. |
| example-exists-prime-ge | scene-2 | scene | M | step 2 | Why n! + 1 leaves the remainder 1 for every number from 2 to n. |
| example-exists-prime-ge | loop | loop | M | the claim | ∀ then ∃ as a game of two players: first the challenge, then the answer. |
| example-exists-prime-ge | motion | motion | M | the claim | Try another number, and see that 7 itself counts. |
| example-exists-prime-ge | motion-build | motion | M | step 2a | See n! + 1 being built, and that its smallest factor changes from n to n without a rule you can guess. |
| ns-square-blowup | hero | hero | E old | top | Growth that feeds on itself has no finite ceiling. |
| ns-square-blowup | scene-1 | scene | M | step 1 | Turn it upside down: 1/u falls at a steady rate. |
| ns-square-blowup | loop | loop | M | step 1 | Feel the speed-up that a still picture cannot show. |
| ns-square-blowup | motion | motion | M | step 1 | Numbers for the same idea: 1/u comes down in a straight line while u races away. |
| bonse | hero | hero | M | top | One quantity passes the other and stays ahead. |
| bonse | scene-1 | scene | M | step 4 | More pots than pebbles, so some pots stay empty. |
| bonse | motion | motion | M | step 3 | The moment when the product passes the square. |
| prime-polynomial | hero | hero | M | top | The primes do not go on for ever, because an old factor comes back in equal steps. |
| prime-polynomial | scene-1 | scene | M | step 3 | The old prime factors stay, and a new one comes each time. |
| prime-polynomial | motion | motion | M | step 2 | The factor comes back at every landing. |
| mertens-first | hero | hero | E old | top | A jumpy sum that stays near a smooth curve. |
| mertens-first | scene-1 | scene | M | step 2 | Count the prime powers in n! one prime at a time, and compare with the size of n! itself. |
| mertens-first | motion | motion | M | step 4 | The difference does not grow. |
| mertens-second | hero | hero | R | top | A climb that never stops and never hurries. |
| mertens-second | scene-1 | scene | M | step 1 | Summation by parts: trade a sum of products for the sum we know from Mertens’ first theorem. |
| mertens-second | motion | motion | M | step 2 | A difference that settles down has a limit. |
| mertens-third | hero | hero | E old | top | Sieve by every prime: less is left each time, never nothing. |
| mertens-third | scene-1 | scene | M | step 1 | Split the logarithm: a main part that Mertens’ second theorem knows, and a small rest that adds up. |
| mertens-third | loop | loop | M | step 2 | The sieve as a process: each prime removes a share of what the earlier ones left. |
| mertens-third | motion | motion | M | step 2 | The product of (1 − 1/p) as something you can count. |
| polya-vinogradov | hero | hero | E old | top | Steps in repeating directions do not get far. |
| polya-vinogradov | scene-1 | scene | M | step 2 | Each wave cancels itself: steps that turn evenly through a full circle add up to nothing. |
| polya-vinogradov | loop | loop | M | step 3 | See the walk stay inside while it grows. |
| polya-vinogradov | motion | motion | M | step 3 | Real numbers for one prime: the distance is far below the bound, and after 23 steps it is 0. |
| zeta-zeros-near-height | hero | hero | E old | top | Zeros never crowd: a window holds few. |
| zeta-zeros-near-height | scene-1 | scene | M | step 4 | Jensen’s bound: many zeros in the small disc would make the function tiny at the centre, compared with the edge. |
| zeta-zeros-near-height | motion | motion | M | step 5 | The count grows, slowly. |
| zeta-zero-free-region | hero | hero | M | top | A border at the edge of the strip without a single zero. |
| zeta-zero-free-region | scene-1 | scene | M | step 3 | The 3-4-1 trick: three values of zeta taken together cannot be small, so none of them is too small. |
| zeta-zero-free-region | motion | motion | M | step 4 | How thin the border gets, in numbers. |
| zeta-classical-zero-free | hero | hero | E old | top | The classical border without zeros. |
| zeta-classical-zero-free | scene-1 | scene | M | step 2 | Take the zeros out, one at a time: what is left has none in the disc and can be measured. |
| zeta-classical-zero-free | scene-2 | scene | M | step 3 | The inequality 3 + 4 cos θ + cos 2θ ≥ 0, as a balance that cannot go under. |
| zeta-classical-zero-free | motion | motion | M | step 3 | The curve touches 0 and never goes below. |
| ns-scaling | hero | hero | E old | top | Zoom in and nothing new appears: the law is the same. |
| ns-scaling | scene-1 | scene | M | step 2 | What zooming does to the energy depends on the dimension: 1, 2 or 3. |
| ns-scaling | loop | loop | M | step 1 | Zoom in and speed up time together. |
| ns-scaling | motion | motion | M | step 1 | Every term gets the same factor, so the equation survives. |
| ns-energy-cancellation | hero | hero | E old | top | Carried along and stretched, with the same amount in each. |
| ns-energy-cancellation | scene-1 | scene | M | step 1 | The work done by the flow on itself is a derivative of something that adds up to nothing. |
| ns-energy-cancellation | loop | loop | M | step 1 | Shape changes, total does not. |
| ns-energy-cancellation | motion | motion | M | step 1 | In equals out, box by box. |
| ns-periodic-uniqueness | hero | hero | E old | top | Same start, same push, same future. |
| ns-periodic-uniqueness | scene-1 | scene | M | step 3 | Look at the difference of two solutions: if it starts at nothing, we want it to stay nothing. |
| ns-periodic-uniqueness | scene-2 | scene | M | step 5 | No energy to start with, and nothing that can add any: none later. |
| ns-periodic-uniqueness | motion | motion | M | step 5 | Grönwall’s bound with numbers: start at 0 and you stay at 0. |
| ns-enstrophy-plane | hero | hero | M | top | In the plane the total spin never grows. |
| ns-enstrophy-plane | scene-1 | scene | M | step 2 | In the plane the spin has one number at each point, not three. That is why nothing can stretch it. |
| ns-enstrophy-plane | motion | motion | M | step 3 | The total of ω² over one box, at four times. |
| ns-plane-global | hero | hero | M | top | In the plane a smooth flow can go on smoothly for ever. |
| ns-plane-global | scene-1 | scene | M | step 2 | Keep finitely many waves: a problem small enough to solve exactly. |
| ns-plane-global | scene-2 | scene | M | step 3 | The step that needs the plane: in flat water the spin cannot be stretched, so the steepness stays under control. |
| ns-plane-global | loop | loop | M | step 1 | Friction takes the smallest waves first. |
| ns-plane-global | motion | motion | M | step 5 | Let the number of waves grow: the pictures settle. |
| ns-space-short-time | hero | hero | M | top | In space a smooth flow stays smooth for a short time. |
| ns-space-short-time | scene-1 | scene | M | step 3 | The step that gives only a short time: the larger the start, the shorter the time we can promise. |
| ns-space-short-time | scene-2 | scene | M | step 7 | Honesty: the theorem says nothing about later times, and whether a flow always stays smooth is not settled. |
| ns-space-short-time | motion | motion | M | step 3 | The time T that the proof gives, for three starts. |
| ns-space-continuation | hero | hero | M | top | A flow goes on as long as its total steepness stays bounded. |
| ns-space-continuation | scene-1 | scene | M | step 3 | Start again shortly before the end, for long enough to get past it. |
| ns-space-continuation | scene-2 | scene | M | step 7 | Turned around: at a breakdown the total steepness must pass every bound. The theorem does not say that this happens. |
| ns-space-continuation | motion | motion | M | step 4 | The old and the new flow are the same where both exist, so they join into one. |
| ns-space-spin | hero | hero | M | top | Watch the largest spin: a smooth flow can only break down if it grows without bound. |
| ns-space-spin | scene-1 | scene | M | step 2 | Take means around a point at every scale: from the very small to the wide, the change adds up to only a logarithm. |
| ns-space-spin | scene-2 | scene | M | step 7 | What the theorem does not say: not that any flow breaks down, and not that the spin stays bounded. |
| ns-space-spin | loop | loop | M | step 4 | At each moment take the highest spin: that is the function b(t) of the theorem. |
| ns-space-spin | motion | motion | M | step 4 | A spin may become as large as you like and still have a finite total. The first curve has one, the second does not. |
| ns-space-slow | hero | hero | M | top | A flow with little steepness at the start stays smooth for ever. |
| ns-space-slow | scene-1 | scene | M | step 2 | Friction wins: below a certain size, what friction takes away is more than what the flow can add. |
| ns-space-slow | scene-2 | scene | M | step 6 | How small is the bound: the start must be this small, and the theorem is silent about anything larger. |
| ns-space-slow | motion | motion | M | step 2 | Below the dot the steepness can only fall. |
| ns-comes-to-rest | hero | hero | M | top | Left alone, the stirring fades, and the mean motion goes on. |
| ns-comes-to-rest | scene-1 | scene | M | step 1 | Friction stops the differences and not the common motion. |
| ns-comes-to-rest | motion | motion | M | step 4 | The same share goes away in the same time. |
| ns-space-trouble-early | hero | hero | M | top | Past a certain time nothing can go wrong. Before it, the theorem is silent. |
| ns-space-trouble-early | scene-1 | scene | M | step 2 | The energy is a budget. It runs out, so a slow moment has to come. |
| ns-space-trouble-early | motion | motion | M | step 2 | A slow moment comes before the budget is used up. |
| ns-space-certificate | hero | hero | M | top | We know the way of the lamp. The boat stays near it, so we know enough about the boat. |
| ns-space-certificate | scene-1 | scene | M | step 3 | The bound grows with time, and it must stay below a limit. |
| ns-space-certificate | motion | motion | M | step 3 | The curve stays below the limit until it is late enough. |
| ns-plane-max-spin | hero | hero | M | top | The hottest spot only cools. |
| ns-plane-max-spin | scene-1 | scene | M | step 5 | At one place it can get warmer, when warmth arrives from elsewhere. |
| ns-plane-max-spin | motion | motion | M | step 5 | All values stay in the band, and the dot goes from the lowest value to the highest. |
| ns-film-backwards | hero | hero | M | top | The same film, in both directions. |
| ns-film-backwards | scene-1 | scene | M | step 4 | The velocity has to turn as well. |
| ns-film-backwards | motion | motion | M | step 4 | Both directions obey the equations. |
| ns-friction-arrow | hero | hero | M | top | The only flow that can run both ways. |
| ns-friction-arrow | scene-1 | scene | M | step 3 | Friction uses up what is stirred. |
| ns-friction-arrow | motion | motion | M | step 3 | Backwards the rule is broken at once. |
| ns-start-decides | hero | hero | M | top | Two starts that are almost the same. |
| ns-start-decides | scene-1 | scene | M | step 4 | The distance grows with time. |
| ns-start-decides | motion | motion | M | step 4 | A smaller error takes longer. |
| ns-spin-grows-smooth | hero | hero | M | top | Thinner and thinner, and nothing tears. |
| ns-spin-grows-smooth | scene-1 | scene | M | step 2 | Sliding makes the stripes thin. |
| ns-spin-grows-smooth | motion | motion | M | step 4 | The spin grows and has a value at every time. |
| ns-mirror-walls | hero | hero | M | top | Two halves that stay each other’s mirror picture, and no wall between them. |
| ns-mirror-walls | scene-1 | scene | M | step 5 | This wall lets the water slide. A real one holds it. |
| ns-mirror-walls | motion | motion | M | step 4 | The closer to the wall, the less the arrow points across. |
| ns-plane-frictionless | hero | hero | M | top | In the plane a smooth flow can go on for ever, even without friction. |
| ns-plane-frictionless | scene-1 | scene | M | step 2 | The flow carries its spin along: the value does not change on the way. |
| ns-plane-frictionless | scene-2 | scene | M | step 4 | Fast growth, but no infinity: a double exponential is steep and has a value at every time. |
| ns-plane-frictionless | motion | motion | M | step 4 | Steep but finite, beside a real blow-up. |
| ns-space-frictionless-short | hero | hero | M | top | Without friction, in space: smooth for a short time, shorter for a larger start. |
| ns-space-frictionless-short | scene-1 | scene | M | step 1 | The danger: the bound for some derivatives seems to need one derivative more than we have. |
| ns-space-frictionless-short | scene-2 | scene | M | step 5 | What happens after T: the theorem is silent, and a proof of 2026 by others says that some such flows break down later. |
| ns-space-frictionless-short | motion | motion | M | step 2 | The larger the start, the shorter the time. It never reaches 0. |
| ns-clay-definitions | hero | hero | E old | top | A flow that repeats: the same in every box. |
| ns-clay-definitions | scene-1 | scene | M | step 1 | Something is a solution, and not everything is: a definition that accepts everything would be worthless. |
| ns-clay-definitions | scene-2 | scene | M | step 2 | Why the pressure must repeat too: a pressure that climbs from box to box would push a flow that repeats. |
| ns-clay-definitions | motion | motion | M | step 1 | The five tests, one after the other. |
| ns-ladyzhenskaya | hero | hero | R | top | In the plane, a flow gathered in a small spot is paid for with steep sides. |
| ns-ladyzhenskaya | scene-1 | scene | M | step 1 | Use the square of the speed, and bound it along each of the two directions in turn. |
| ns-ladyzhenskaya | motion | motion | M | step 1 | Squeeze the bump and watch both sides. |
| ns-sobolev-six | hero | hero | E old | top | Steepness limits how much is large, not how high the peak is. |
| ns-sobolev-six | scene-1 | scene | M | step 2 | Why the number six: only one exponent is left unchanged when the picture is zoomed. |
| ns-sobolev-six | motion | motion | M | step 2 | Six is the exponent that survives zooming. |
| liouville-space | hero | hero | E old | top | In balance and bounded: the same everywhere. |
| liouville-space | scene-1 | scene | M | step 2 | The value at a point is the mean over any ball around it, so a wide ball controls the slope at its centre. |
| liouville-space | scene-2 | scene | M | step 4 | Take the ball as large as you like: the slope at the centre is squeezed to zero. |
| liouville-space | motion | motion | M | step 3 | A larger ball gives a smaller bound. |
| smooth-extension | hero | hero | E old | top | What settles down in every way can be carried on smoothly. |
| smooth-extension | scene-1 | scene | M | step 2 | Borel’s lemma: any list of derivatives is met by some smooth function, built one term at a time with terms that shrink fast. |
| smooth-extension | motion | motion | M | step 4 | Each matched derivative removes one kind of corner. |
| erdos-1084-easy-upper-d2 | hero | hero | E old | top | Only so many points can be exactly 1 from one point. |
| erdos-1084-easy-upper-d2 | scene-1 | scene | M | step 2 | Cut “upwards” into three slices of 60 degrees. |
| erdos-1084-easy-upper-d2 | scene-2 | scene | M | step 3 | Two arrows in one slice end too close together. |
| erdos-1084-easy-upper-d2 | motion | motion | M | step 6 | Count the pairs and compare with 3n. |
| anning-erdos | hero | hero | M | top | Infinitely many points with whole distances stand in one row. A few points need not. |
| anning-erdos | scene-1 | scene | M | step 3 | Three pegs that are not in one row leave room for only a few more. |
| anning-erdos | motion | motion | M | step 3 | Each pair of differences has at most two points. |
| erdos-835 | hero | hero | E old | top | One colour too few. |
| erdos-835 | scene-1 | scene | M | step 1 | One colour class is a Steiner system: every smaller set lies in exactly one tray of that colour. |
| erdos-835 | scene-2 | scene | M | step 6 | Each standard case is refuted by a finite search: long, and it ends. |
| erdos-835 | motion | motion | M | step 2 | Counting alone rules out k = 3, 5, 7 and 8. |
| erdos-889-v0-gt-1 | hero | hero | E hq | top | Soon one number brings two new primes at once. |
| erdos-889-v0-gt-1 | scene-1 | scene | M | step 1 | Large primes are always new: a prime larger than the walk so far cannot have been met. |
| erdos-889-v0-gt-1 | motion | motion | M | step 5 | Try a start and see where two new primes arrive. |
| erdos-269-infinite | hero | hero | E old | top | A sum of ever smaller pieces that is never a fraction. |
| erdos-269-infinite | scene-1 | scene | M | step 1 | Small tails are enough: a number that every fine ruler misses by a little, and never by nothing, is not a fraction. |
| erdos-269-infinite | scene-2 | scene | M | step 5 | Adding up three zones: the next few terms, the middle stretch and the far tail, each small for its own reason. |
| erdos-269-infinite | motion | motion | M | step 2 | How fast the crates grow and the drops shrink. |
| loomis-whitney | hero | hero | E old | top | A body cannot be large if its three shadows are small. |
| loomis-whitney | scene-1 | scene | M | step 2 | Use the tool twice: first inside each layer, then across the layers. |
| loomis-whitney | motion | motion | M | step 3 | For a box the two sides are equal. That is the extreme case. |
| mathlib-sperner | hero | hero | M | top | Colour by the rule, and some small triangle gets all three colours. |
| mathlib-sperner | scene-1 | scene | M | step 2 | Count doors: a tile with all colours has exactly one, any other has none or two. |
| mathlib-sperner | loop | loop | M | step 4 | The door walk: you cannot be trapped, so you arrive. |
| mathlib-sperner | motion | motion | M | step 4 | Change the colours, keep the rule: the count stays odd. |
| hidden-orchard-squares | hero | hero | M | top | Four trees that cannot be seen from the corner, although the orchard is open. |
| hidden-orchard-squares | scene-1 | scene | M | step 2 | Every tree gets its own prime. |
| hidden-orchard-squares | motion | motion | M | step 5 | For each tree of the square you can check the tree in front of it. |
| lattice-polygons | hero | hero | M | top | The square fits on the crossings. The other polygons do not. |
| lattice-polygons | scene-1 | scene | M | step 3 | The polygon would shrink for ever, and whole numbers do not allow that. |
| lattice-polygons | motion | motion | M | step 2 | How a polygon on the crossings gives a smaller one. |
| bar-tiling | hero | hero | M | top | The number of stones fits, and still the bars cannot cover the board. |
| bar-tiling | scene-1 | scene | M | step 3 | Only the corner that is left over matters. |
| bar-tiling | motion | motion | M | step 2 | The four colours are not equally frequent. |
| conway-soldiers | hero | hero | M | top | The army comes far, and still one row too short. |
| conway-soldiers | scene-1 | scene | M | step 5 | All squares below the line weigh as much as the goal alone. |
| conway-soldiers | motion | motion | M | step 2 | How an army comes to row 4. |
| fibonacci-nim | hero | hero | M | top | The winning move is the smallest group. |
| fibonacci-nim | scene-1 | scene | M | step 4 | The next part is more than twice as large as the last move, so the other player cannot take it. |
| fibonacci-nim | motion | motion | M | step 1 | How to win from 12 coins. |
| kings | hero | hero | M | top | A king comes to every other team in one or two steps. |
| kings | scene-1 | scene | M | step 7 | The third king is not the first. |
| kings | motion | motion | M | step 2 | How to see who is a king. |
| knight-tour | hero | hero | M | top | A closed tour: every square once, and back to the start. |
| knight-tour | scene-1 | scene | M | step 8 | Two tours become one by the exchange of two steps. |
| knight-tour | motion | motion | M | step 1 | How a tour visits every square once. |
| l-tiles | hero | hero | M | top | One square is taken, and L-shaped tiles cover the rest. |
| l-tiles | scene-1 | scene | M | step 6 | The tile in the middle takes one square of each of the other three quarters. |
| l-tiles | motion | motion | M | step 7 | The same trick, again and again. |
| peg-solitaire | hero | hero | M | top | One hollow is empty, and the first marble jumps. |
| peg-solitaire | scene-1 | scene | M | step 7 | The last marble can stand in five hollows, and in no other. |
| peg-solitaire | motion | motion | M | step 3 | A game that ends in the middle does exist. |
| lights-out | hero | hero | M | top | A press changes a lamp and its neighbours. |
| lights-out | scene-1 | scene | M | step 9 | One lamp alone can be impossible to switch off. |
| lights-out | motion | motion | M | step 13 | All lamps lit: there is always a way. |
| bricks | hero | hero | M | top | Turning some of the bricks fills a box that is not a multiple. |
| bricks | scene-1 | scene | M | step 6 | The volume fits, and still it is impossible. |
| bricks | motion | motion | M | step 4 | How the box of 1 by 5 by 6 is filled. |
| dominoes | hero | hero | M | top | With at most three missing squares, equal numbers are enough. |
| dominoes | scene-1 | scene | M | step 8 | A corner without neighbours cannot be covered. |
| dominoes | motion | motion | M | step 4 | Two new rows keep a covered board covered. |
| p-in-np | hero | hero | M | top | What is quick to answer is quick to check. |
| p-in-np | scene-1 | scene | M | step 2 | A machine inside a machine: the checker runs the answering machine as a part of itself. |
| p-in-np | scene-2 | scene | M | step 6 | Why prove something so easy: it tests the definitions. Whether the rest of the wall holds more is not settled, and this page does not help to settle it. |
| p-in-np | loop | loop | M | step 5 | The certificate is empty: nothing in it was used. |
| p-in-np | motion | motion | M | step 4 | What “polynomial time” keeps out. |
| reduction-to-p | hero | hero | M | top | Translate, then ask: two quick machines in a row are one quick machine. |
| reduction-to-p | scene-1 | scene | M | step 3 | In each step a machine writes at most a fixed number of symbols. So a quick translator cannot write an enormous text. |
| reduction-to-p | motion | motion | M | step 4 | The second machine counts its time in the length of the translated question. |
| reduction-to-np | hero | hero | M | top | A hint that is too long is cut to the length that counts. |
| reduction-to-np | scene-1 | scene | M | step 4 | A short hint is not changed. A long one is cut. |
| reduction-to-np | motion | motion | M | step 3 | How a machine that cannot count cuts a word: with one mark for each symbol. |
| np-union | hero | hero | M | top | One note for each question, and a mark that says for which. |
| np-union | scene-1 | scene | M | step 4 | Two hints in one: every bit has a mark that says whose it is. |
| np-union | motion | motion | M | step 3 | How two questions are asked one after the other, although the first one uses up its input. |
| np-complete-fast | hero | hero | M | top | All questions of NP can be brought to one table, and the chair there is empty. |
| np-complete-fast | scene-1 | scene | M | step 5 | Two rules in a row are one rule: what reaches B also reaches C. |
| np-complete-fast | motion | motion | M | step 2 | One question of A, answered with a machine for B, and what it costs at most. |
| sat-in-np | hero | hero | M | top | With the list in hand it is quick to check: every tray has a token that stands upright. |
| sat-in-np | scene-1 | scene | M | step 4 | One clause without a true literal is enough to make the formula false. |
| sat-in-np | motion | motion | M | step 3 | One walk through the list for each literal: this is why the time grows like a square. |
| fermat-right-triangle | hero | hero | M | top | No right triangle with whole sides has a square for its area. |
| fermat-right-triangle | scene-1 | scene | M | step 1 | Make x and y coprime: divide out what the sides share, and the shape stays. |
| fermat-right-triangle | loop | loop | M | step 4 | The descent: each step gives a strictly smaller whole number, and that cannot go on. |
| fermat-right-triangle | motion | motion | M | step 4 | Look for a square in a small table, and find none. |
| schur-fermat-mod-p | hero | hero | M | top | Fermat’s equation has solutions in remainders. |
| schur-fermat-mod-p | scene-1 | scene | M | step 1 | Triangles of one colour: with enough points, some triangle has all its sides in one colour. |
| schur-fermat-mod-p | motion | motion | M | step 3 | Small primes may have no solution. Large ones always do. |
| journey | hero | hero | M | /learn/ | You are welcome, and this is where it starts. |
| journey | kernel-loop | loop | M | /learn/ and /learn/how-lean-checks/ | What the Lean kernel does: a small, strict test that every step must pass. It does not judge whether the tower is the one you wanted. |
| journey | station-1 | station | M | /learn/, chapter 1 | Chapter 1, First steps. |
| journey | station-2 | station | M | /learn/, chapter 2 | Chapter 2, Fermat’s whole numbers. |
| journey | station-3 | station | M | /learn/, chapter 3 | Chapter 3, Counting and colouring. |
| journey | station-4 | station | M | /learn/, chapter 4 | Chapter 4, The primes. |
| journey | station-5 | station | M | /learn/, chapter 5 | Chapter 5, The zeta function. |
| journey | station-6 | station | M | /learn/, chapter 6 | Chapter 6, Tools of analysis. |
| journey | station-7 | station | M | /learn/, chapter 7 | Chapter 7, Flows. |
| journey | station-8 | station | M | /learn/, chapter 8 | Chapter 8, Machines. |
| home | hero | hero | E hq | / | Every step is tested before it is used. |
| human-needed | hero | hero | E hq | /human-needed/ (chosen in lean/art/pictures.json as “review”; measured on 2026-12-27: the landing page does not show it) | An invitation to read. |
| findings | hero | hero | E hq | /findings/ | Two kinds of result, kept apart. |
| graph | hero | hero | E old | /graph/ | What rests on what. |
| centilean | hero | hero | E old | /centilean/ | We play against what we do not know. |
| centilean | scene-1 | scene | M | /centilean/, at “Choosing what to do next” | An outline: the moves are planned, and each still has to be played. |
| fermat-margin | hero | hero | E hq | /fermat-margin/ | The workbench as a whole. |
| fermat-margin | library | hero | E hq | /fermat-margin/library/ | What the era library holds, and what it leaves out. |
| fermat-margin | checker | hero | E hq | /fermat-margin/checker/ | The check that lets only old tools through. |
| fermat-margin | descent | hero | E hq | /fermat-margin/ | Descent ends. |
| fermat-margin | judges | hero | E hq | /fermat-margin/judges/ | Three judges, who may disagree. |
| fermat-margin | observations | hero | E hq | /fermat-margin/observations/ | Every observation is kept. |
| millennium | hero | hero | M | /millennium/ | Seven problems, seen from here. |
| millennium | navier-stokes | hero | M | /millennium/navier-stokes/ | Does a smooth flow stay smooth? The picture shows a question, not an answer. |
| millennium | riemann | hero | M | /millennium/riemann/ | Do all the zeros lie on one line? The page, not the picture, says what others have released and what it means. |
| millennium | p-vs-np | hero | M | /millennium/p-vs-np/ | Checking a path is quick. Whether finding one is always quick is not settled. |
| millennium | bsd | hero | M | /millennium/bsd/ | Points on a curve. |
| millennium | yang-mills | hero | M | /millennium/yang-mills/ | A field on a lattice. |
| millennium | hodge | hero | M | /millennium/hodge/ | Shapes inside shapes. |
| millennium | poincare | hero | M | /millennium/poincare/ | The one that Clay counts as solved, by others. |
| ns-space-helicity | hero | hero | M | top | A flow has a handedness in total, and without friction it keeps it. |
| ns-space-helicity | scene-1 | scene | M | the step that explains what the helicity measures | Where the idea comes from: for two thin rings of whirl, the helicity is tied to how they are linked. |
| ns-space-helicity | motion | motion | M | the claim | The helicity is a number with a sign. Mirror the flow and the sign turns. |
| ns-plane-friction-to-zero | hero | hero | M | top | Less friction, and the flow in the plane tends to the frictionless one. |
| ns-plane-friction-to-zero | scene-1 | scene | M | the step that bounds the difference of the two flows | Measure the distance between the two flows at one time, and see it shrink with the friction. |
| ns-plane-friction-to-zero | motion | motion | M | the claim | Ten times less friction, a hundred times less squared distance at most. |
| ns-space-friction-to-zero | hero | hero | M | top | In space, for a short time, less friction brings the flow close to the frictionless one, everywhere. |
| ns-space-friction-to-zero | scene-1 | scene | M | the step that finds one time for every friction | One time T that works for every viscosity: take the shortest that any of them needs. |
| ns-space-friction-to-zero | motion | motion | M | the claim | The room shrinks with the friction, more slowly than in the plane, and is 0 at viscosity 0. |
| ns-space-same-height | hero | hero | M | top | A flow that looks the same at every height does not break down. |
| ns-space-same-height | scene-1 | scene | M | the step that reduces the flow to the plane | One level tells everything: the problem becomes one in the plane. |
| ns-space-same-height | motion | motion | M | the claim | What the condition means, and what it leaves out. |

The scene of each item and what must be true in it are in the JSON. The implementer makes pictures from the JSON, not from this table.

Note on neighbours: `mertens-first` and `fermat-right-triangle` name `fermat-margin` because of its picture `descent` (a staircase going
down). The sorting test for these two must include that picture.
