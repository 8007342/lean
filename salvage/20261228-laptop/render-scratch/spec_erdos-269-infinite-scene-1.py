says='Step 1 of the page. Caption: Some rulers miss this number by only a tiny part of a notch, as tiny as you like, and never by nothing. A fraction cannot do that.'
stands={'the level of the light': 'the sum of 1 / L_n for the set of all primes, about 1.7877, computed', 'a ruler with b notches for each unit': 'the fractions with denominator b'}
source=['lean/explain/erdos-269-infinite.md', 'lean/art/tools/packing_table.py']
counts={'rulers': 2, 'jars': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third ruler, or a level at another height, rejects the candidate.'
over='the jar with its light, both rulers with all notches, and the two red threads at the level'
limits='Two rulers show the idea and prove nothing. A caption must not say that being missed by every ruler is special: every irrational number is. What is special is how near some rulers come. The height is a computed value for one set P.'
prompt='Setting: a very bright greenhouse in the late morning with pale glass and white posts, a plain light floor, and one long, empty wooden table. At the left beside the table stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim under a light brown packing apron, and holds one hand out to the right. On the right half of the table stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, and holds one hand out to the left. The left half of the table is empty. No jar, no rulers, no sticks, no crates, no bottles, no glass vessel, no writing, no candle, no book, no crown.'
neg='jar, rulers, sticks, crates, bottles'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two rulers, the second with finer notches","yes: 3 and 7 notches for each unit"),("The level is on no notch of either, and lies between two notches of each","yes: the nearest notch is "+str(C["nearestNotchPx"]["3"])+" and "+str(C["nearestNotchPx"]["7"])+" pixels away")]
