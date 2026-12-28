says='Step 2 of the page: use the tool twice, first along one column, with x and y fixed, and then over the floor.'
stands={'a column': 'all points of the body over one square of the floor', 'the two thin shadows': 'g(y, .) and h(x, .) for this column'}
source=['lean/explain/loomis-whitney.md', 'lean/figures/loomis-whitney-shadows.html']
counts={'blocksOfTheBody': 8, 'blocksOfTheColumns': 8, 'columns': 5, 'shadows': 2, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A block or a shadow more or less rejects the candidate.'
over='all sixteen blocks and the two shadows'
limits='The caption says that it is the same body, once whole and once taken apart. The two shadows are drawn straight, one along each direction, and not as the one lantern would throw them. The shadows of the other columns and the shadow on the floor are left out.'
prompt='Setting: a quiet courtyard in the evening, dark violet and blue, lit by a warm lantern. In the middle three clean white boards meet in a corner, one on the floor, one behind and one at the left, all three empty, exactly as in picture 2. At the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a dark evening-blue tunic with teal stepped trim; it holds a small lantern on a pole over the boards. At the left in front stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. No blocks, no boxes, no dark shapes on the boards, no crates, no tower, no writing, no candle, no book, no crown.'
neg='blocks, boxes, dark shapes on the boards, crates, tower'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The columns have as many blocks as the body","yes: "+str(C["blocksOfTheColumns"])+" and "+str(C["blocksOfTheBody"])),("One column is lit","yes, with "+str(C["litColumnBlocks"])+" blocks"),("Its shadows are as high as the column","yes: two shadows, one on each wall, computed")]
