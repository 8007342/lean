says='Step 3 of the page: 3 + 4 cos x + cos 2x is never below 0. The program finds the least value 0, at 180 degrees.'
stands={'three, four and one weights': 'the numbers 3, 4 and 1 of the inequality', 'the brackets': 'the sum cannot go under 0'}
source=['lean/explain/zeta-classical-zero-free.md', 'lean/art/tools/garden_wall.py']
counts={'hooks': 3, 'weights': 8, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A ninth weight rejects the candidate.'
over='the beam with its brackets, the hooks and the eight weights, the flowers and the bare strip'
limits='The picture shows the numbers 3, 4 and 1 and that the sum cannot sink. It does not show the cosines.'
prompt='Setting: a very tall old garden wall covered with dark green leaves, which fills the background and runs out of the top of the picture; along its right edge one smooth bare strip of cream stone, wide below and slowly narrower above, exactly as in picture 2; right of the wall a pale evening sky in warm golden light, and grass in front. On the wall is one level brown wooden beam on two dark iron brackets; nothing hangs from it. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim with a brown belt; both arms hang down. In the middle stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna and looks up. No cane, no stick, no weights, no hooks, no flowers, no lamps, no scale, no ladder, no writing, no candle, no book, no crown.'
neg='weights, hooks, flowers, lamps, scale, ladder'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Hooks carry three, four and one weights, in this order","yes: "+str(C["weights"])),("The beam is level or above","yes, level. It lies on two brackets: it can go up, but not down")]
