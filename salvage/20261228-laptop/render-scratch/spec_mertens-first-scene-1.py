says='Step 2 of the page: count the prime factors of n! one prime at a time, and compare with the size of n! itself. Here n = 10.'
stands={'the four piles': '10! has the factor 2 eight times, 3 four times, 5 twice and 7 once', 'the heap in the pan': '10! as a whole', 'the stair and the rail': 'the sum of (log p) / p, and log x: exact up to 31'}
source=['lean/explain/mertens-first.md']
counts={'piles': 4, 'tilesInThePiles': 15, 'tilesInTheHeap': 15, 'heaps': 1, 'scales': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fifth pile rejects the candidate.'
over='the four piles, the pan with the heap, and its three cords'
limits='In the heap some tiles hide others. A caption should not let the reader count it.'
prompt='Setting: a green hillside on a bright morning. Behind, an uneven grey stone stair climbs to the right, with one smooth curved red handrail above it. At the right a wooden post with an arm carries one round hanging scale with a plain white dial and no marks; the dial has exactly one red needle, and nothing hangs from it. In the middle, left of the scale, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, one tail, and a loose cream tunic with teal stepped trim; both arms hang down. In front of the middle on the grass stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, with a small piece of white chalk in one hand. The grass in front is empty. The axolotl has exactly one tail: it lies on the left side of the picture, left of the body, and its tip points up; on the other side of the body there is no tail. No pan, no cords, no piles on the grass, no tiles on the grass, no second scale, no numbers on the dial, no writing, no candle, no book, no crown.'
neg='piles on the grass, tiles on the grass, second scale, numbers on the dial'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The piles get smaller from left to right","yes: "+", ".join(str(v) for v in C["piles"].values())),("The tiles carry no digits or letters","yes"),("One heap, one scale","yes, and the heap has the same "+str(C["tilesInTheHeap"])+" tiles as the piles together")]
