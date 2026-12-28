says='Step 3 of the page: three values of zeta taken together cannot all be small. This is the inequality 3 + 4 cos + cos >= 0.'
stands={'the three cans': 'zeta near 1, near 1 + it and near 1 + 2it', 'the bowl that is not empty': 'the product stays above a bound'}
source=['lean/LeanBoard/Statements/ZeroFreeRegion.lean', 'lean/explain/zeta-zero-free-region.md', 'tools/figures/zeta-zero-free-region-cosine.lua']
counts={'cans': 3, 'bowls': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A fourth can or an empty bowl rejects the candidate.'
over='the three cans, the bowl with the water, and the streams'
limits='The sizes of the cans are not the weights 3, 4 and 1; a caption must not say so.'
prompt='Setting: a grey-green lawn in early mist with pale pink light, soft bushes with small white flowers far behind. In the middle stands one plain wooden plank on two short legs, and a thin wooden bar hangs above it. On the right end of the plank stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. Right of the plank stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim; it watches. The plank is empty, and the grass before it is empty. No watering cans, no buckets, no bowl, no water, no pond, no wall, no lamp, no path, no writing, no candle, no book, no crown.'
neg='watering cans, buckets, bowl, water, pond, wall, lamp, path'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly three cans, of three clearly different sizes","yes, in the ratio "+" to ".join(str(x) for x in C["sizes"])),("One bowl","yes"),("The bowl holds water","yes, and the program checks that all three streams fall into it")]
