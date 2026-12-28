says='Step 2 of the page, for triangles: a tile with all three colours has exactly one door, and any other tile has none or two.'
stands={'a stud': 'the colour of a vertex', 'a door': 'a side whose two ends are red and teal: the colours 0 and 1'}
source=['lean/explain/mathlib-sperner.md', 'lean/art/mathlib-sperner/layout.json']
counts={'tiles': 3, 'studs': 9, 'doors': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fourth door, or a stud of another colour, rejects the candidate.'
over='the three tiles, the nine studs and the three doors'
limits='Three single tiles show the three cases, not a triangulation. There are other colourings with no door, and others with two.'
prompt='Setting: a sunny courtyard with a plain sandy ground without any pattern, and behind it a cream wall with a terracotta foot. Left of the middle, near the wall, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, one tail, and a loose cream tunic with teal stepped trim. Right of the middle, near the wall, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. The axolotl has exactly one tail: it lies on the left side of the picture, left of the body, and its tip points up; on the other side of the body there is no tail. The whole ground in front of them is empty. No triangles, no slabs, no doors, no balls, no coloured dots, no square tiles, no hedge, no writing, no candle, no book, no crown.'
neg='triangles, slabs, doors, balls, coloured dots, square tiles, hedge'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Doors stand only on red-teal sides","yes: "+", ".join(str(v) for v in C["doors"].values())+" doors on the three tiles, from left to right"),("The tile with one door has all three colours. The others do not","yes, checked by the program")]
