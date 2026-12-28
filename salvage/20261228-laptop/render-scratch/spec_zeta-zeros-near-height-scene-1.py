says="Step 4 of the page: Jensen's bound. Many zeros in the small disc would make the function tiny at the centre, compared with the edge."
stands={'the centre': '2 + iT', 'the pole': 'the line with real part 1/2', 'the two hoops': 'the discs with the radii 15/8 and 7/4', 'the lamps': 'zeros', 'the two glass beads': 'where the light is compared: in the middle and on the large hoop'}
source=['lean/explain/zeta-zeros-near-height.md']
counts={'hoops': 2, 'lampsInTheSmallHoop': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third hoop, or a lamp between the hoops, rejects the candidate.'
over='the two hoops with their pegs, wire and beads, and the pole and its lamps'
limits='The lamps are evenly spaced, with the mean distance of zeros at the height 1000000. They are not single zeros. A caption must not say that all zeros lie on this line: that is the Riemann hypothesis, and the theorem does not need it.'
prompt='Setting: the end of a garden at blue hour, just after sunset: a dark blue sky, a dark lawn, a low dark hedge. In the middle the lawn and the sky are empty. Right of the middle stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna on a small wooden three-legged stool; both arms hang down. At the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, one tail, and a loose cream tunic with teal stepped trim; both arms hang down. The axolotl has exactly one tail: it lies on the right side of the picture, right of the body, and its tip points up; on the other side of the body there is no tail. No hoops, no rings, no pole, no lamps, no moon, no stars, no post, no writing, no candle, no book, no crown.'
neg='hoops, rings, pole, lamps, moon, stars, post'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly two hoops with the same centre","yes, with the radii 15/8 and 7/4 of the page"),("All counted lamps are inside the small one","yes: "+str(C["lampsInTheSmallHoop"])+" lamps. None is between the hoops")]
