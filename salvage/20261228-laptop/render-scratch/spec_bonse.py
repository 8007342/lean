says="The theorem says: 30 is the largest number for which all smaller numbers above 1 without a common factor with it are primes. The reason is Bonse's inequality: from n = 4 on, the product of the first n primes is larger than the square of the next prime."
stands={'a dark pile': 'the product of the first n primes. It has one slab for each prime, and the slab for p is ln p thick, so the height is the logarithm of the product', 'a pale pile': 'the square of the next prime: two slabs of that prime', 'the seven golden beads': '7, 11, 13, 17, 19, 23 and 29', 'the pair that Tlatoāni stands at': 'n = 4: 210 and 121'}
source=['lean/LeanBoard/Statements/Bonse.lean', 'lean/explain/bonse.md']
counts={'pairs': 6, 'slabsInTheDarkPiles': [1, 2, 3, 4, 5, 6], 'slabsInAPalePile': 2, 'beads': 7, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. The hilltop behind him must be plain: painted stones or piles beside the exact ones reject the candidate. One tail, three gills on each side.'
over='all slabs of the twelve piles, the seven beads and their string'
limits='The heights are logarithms: the last product is about a hundred times the last square, not twice. A caption should say so. The slab that Mācron lifts is not in the overlay.'
prompt='Setting: an open grassy hilltop after rain, with low clear light from the left, a pale sky and soft far green hills. The hilltop is one large, plain, empty lawn. In front, near the middle, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim. It holds both hands a little apart in front of it, with nothing between them. Right of it, further back, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it carries one flat dark slate slab with both hands. No piles of stones, no towers, no walls, no blocks, no pillars, no necklace, no beads, no stairs, no path, no writing, no candle, no book, no crown.'
neg='stone piles, towers, walls, blocks, pillars, beads, necklace, stairs, path, scales'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Six pairs. In the first three the pale pile is higher, in the last three the dark one","yes, computed: "+", ".join(f"{a} and {b}" for a,b in C["pairs"])+" (dark and pale). The program also checks that only the last dark pile leaves the picture"),
 ("Exactly seven golden beads",f"yes, for {', '.join(map(str,C['beads']))}: the numbers from 2 to 29 without a common factor with 30")]
