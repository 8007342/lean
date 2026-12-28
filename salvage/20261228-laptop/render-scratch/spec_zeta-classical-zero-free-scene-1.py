says='Step 2 of the page: take the zeros out of the disc, one at a time. What is left has none there and can be measured.'
stands={'the round patch': 'the disc', 'the four flowers on the stool': 'the zeros that were taken out', 'the bare strip on the right': 'the region of the theorem: c / log t wide'}
source=['lean/explain/zeta-classical-zero-free.md', 'lean/art/tools/garden_wall.py']
counts={'flowersOnTheStool': 4, 'flowersInThePatch': 0, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fifth flower on the stool, or a flower in the patch or in the bare strip, rejects the candidate.'
over='the four flowers, all flowers of the wall, the round patch and the bare strip'
limits='The places of the flowers on the wall are invented. A caption must not say where zeros lie. The left edge of the wall is outside the picture.'
prompt='Setting: a very tall old garden wall covered with dark green leaves, which fills the background and runs out of the top of the picture; along its right edge one smooth bare strip of cream stone, wide below and slowly narrower above, exactly as in picture 2; right of the wall a pale evening sky in warm golden light, and grass in front. In the middle of the wall is one round patch of smooth light green leaves. In front stands one small wooden stool with an empty top. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim with a brown belt; both arms hang down. At the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No cane, no stick, no flowers anywhere, no petals, no ladder, no lamps, no writing, no candle, no book, no crown.'
neg='flowers, petals, ladder, lamps'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The patch is round","yes, a circle"),("No flower is left inside it","yes: the program keeps all flowers of the wall out of it"),("The flowers on the stool can be counted: four","yes, "+str(C["pickedFlowers"]))]
