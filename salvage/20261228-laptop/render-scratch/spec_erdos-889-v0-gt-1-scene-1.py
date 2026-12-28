says='Step 1 of the page: a prime larger than the walk so far cannot have been met. The walk is 21, 22, 23, and the prime 23 is new.'
stands={'the three stones': '21, 22 and 23', 'the seeds in the tray': 'the primes 2, 3, 7 and 11, met on the first two stones', 'the large blue seed': 'the prime 23'}
source=['lean/explain/erdos-889-v0-gt-1.md']
counts={'stones': 3, 'seedsInTheTray': 4, 'seedsOnTheStones': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second seed on a stone rejects the candidate.'
over='the tray with its four seeds, and the large seed, and both arms of Tlatoāni'
limits='What counts is that the prime is larger than the number of steps, here 2. The stone 23 has only one new prime, so it is not yet the end of the search.'
prompt='Setting: a greenhouse pond at noon with calm green water, a low cream wall and pale glass with white posts behind. Exactly three flat round grey stepping stones lie in the water in a row, all empty on top. On the green bank at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; its arms are not in the picture. On the middle stone stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, turned to the right. No seeds, no balls, no tray, no petals, no ice, no glow, no writing, no candle, no book, no crown.'
neg='seeds, balls, tray, petals, ice, glow'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One seed is clearly larger than every seed in the tray","yes: the areas are as the primes, "+str(C["onTheStone"][0])+" on the stone, and "+", ".join(map(str,C["inTheTray"]))+" in the tray")]
