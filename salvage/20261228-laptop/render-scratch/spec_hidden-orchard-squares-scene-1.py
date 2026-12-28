says='Step 2 of the page: every tree of the square gets its own prime.'
stands={'the four trees': '(x, y), (x, y + 1), (x + 1, y) and (x + 1, y + 1)', 'the corners of a tag': 'its prime: 2 is the lens, 3, 5 and 7', 'to the right': 'x grows', 'away from the viewer': 'y grows'}
source=['lean/explain/hidden-orchard-squares.md']
counts={'trees': 4, 'tags': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting and count the corners of each tag.'
over='the four tags with their strings'
limits='The primes are those of the first example of the page, which finds the square at (174, 20). The nearest hidden square is another one, at (14, 20). The trees stand near here and are not hidden: they are a model.'
prompt='Setting: a courtyard on a clear, bright morning in late autumn, with a plain stone floor without pattern and a cream wall with a terracotta foot under a pale blue sky. Exactly four small thin bare trees in round terracotta pots stand in a square, two in front and two behind. At the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a moss green scarf, and looks along the front row. At the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. No tags, no labels, no fruit, no leaves, no fifth tree, no writing, no candle, no book, no crown.'
neg='tags, labels, fruit, leaves, fifth tree'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Four trees, four tags","yes: "+str(C["trees"])+" and "+str(C["tags"])),("All tags have different shapes","yes: they have 2, 3, 5 and 7 corners")]
