says='Step 4 of the page: three pegs that are not in one row leave room for only finitely many more.'
stands={'the three tall pegs': 'A, B and C', 'the three low pegs': 'the only other points of the plane at whole distances from all three'}
source=['lean/explain/anning-erdos.md', 'lean/figures/anning-erdos-pairs.html']
counts={'tallPegs': 3, 'lowPegs': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A seventh peg rejects the candidate.'
over='the six pegs and the red string'
limits='The low pegs are places that fit the three tall ones. They do not all fit each other: a caption must not say that all six have whole distances. The bound of the theorem for this triangle is 126, and it is not sharp.'
prompt='Setting: a wide, flat, empty strip of grey gravel in even bright forenoon light, and behind it a low cream wall with a greenhouse of pale glass and white posts. Behind at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a short indigo work jacket with teal stepped trim. Behind at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it holds up a small wooden mallet. The gravel in front is empty. No pegs, no string, no stones, no pots, no plants, no writing, no candle, no book, no crown.'
neg='pegs, string, stones, pots, plants'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The three pegs are not on one line","yes: their distances are 3, 4 and 5"),("The other pegs are few","yes: the program finds "+str(len(C["otherPlaces"]))+" other places in the whole plane, and all are in the picture")]
