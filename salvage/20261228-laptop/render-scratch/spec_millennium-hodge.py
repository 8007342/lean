says='Shapes inside shapes: the page asks which classes of a shape come from smaller shapes inside it.'
stands={'the island': 'a shape', 'the wall': 'a smaller shape inside it'}
source=['site/millennium/hodge/index.html']
counts={'islands': 1, 'walls': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. The island must be a complete ring, the wall must be on grass all the way round, and no second wall may be there.'
over='the wall of 72 stones'
limits='The layer keeps at least 40 pixels from both friends, the telescope and the spyglass (measured: gapToTheFriends_px). Lake and island are for the painter. The whole wall must stand on the grass of the ring. Only a picture for "a shape inside a shape". The wall is no algebraic subvariety, and the island is no example of the conjecture. The caption must not say so.'
prompt='Setting: a lookout at the edge of a garden, in very clear air in the late afternoon. In front is a plain sandy terrace and a low wall of pale stone. At the left on the terrace stands the pink axolotl exactly as drawn in picture 1: smooth round head, long soft feathery coral gills with frilled edges, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a closed travel satchel; it is seen from the side and looks through a brass telescope on a wooden stand. On the wall at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, cyan eyes and one antenna; it looks out into the distance through a small brass spyglass. Beyond the wall, far below, lies a wide plain green land with one large calm blue lake in the middle. In the lake lies one flat green island in the shape of a ring with a narrow beach, and in the middle of the ring one sees the water again. The island is a complete ring of plain grass. No wall on the island, no stones, no road, no houses, no trees, no boats, no people, no flag, no trophy, no medal, no letters, no digits, no writing, no candle, no book, no crown.'
neg='wall on the island, stones, road, houses, trees, boats'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One ring-shaped island","yes, with one hole"),("One closed wall","yes: "+str(C["stones"])+" stones, the last one beside the first")]
