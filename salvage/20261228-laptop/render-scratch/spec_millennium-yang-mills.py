says='A field on a lattice: physicists often put a field on the lines of a grid.'
stands={'the posts': 'the points of a lattice', 'the wires': 'the lines between neighbours, on which the field lives', 'the bright square': 'the smallest closed way in the lattice'}
source=['site/millennium/yang-mills/index.html']
counts={'posts': 77, 'wires': 136, 'litWires': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. No painted fence, post or wire may be beside the exact ones.'
over='the posts and the wires'
limits='The layer keeps at least 40 pixels from both friends, the telescope and the spyglass (measured: gapToTheFriends_px). The hill is for the painter; all posts must stand on its grass. In the layout at least 40 pixels of the hill are round the layer (measured: hillRoundTheLayer_px). The lattice of the picture is flat, and the question of the page is about four dimensions. The page does not speak of lattices, so the caption must say that this is only a picture. The bright square is no answer and no mass gap.'
prompt='Setting: a lookout at the edge of a garden, in very clear air in the late afternoon. In front is a plain sandy terrace and a low wall of pale stone. At the left on the terrace stands the pink axolotl exactly as drawn in picture 1: smooth round head, long soft feathery coral gills with frilled edges, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a closed travel satchel; it is seen from the side and looks through a brass telescope on a wooden stand. On the wall at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, cyan eyes and one antenna; it looks out into the distance through a small brass spyglass. Beyond the wall, far below, lies a wide plain green land with one large grassy hill in the middle. Its broad smooth side leans towards us. The hill has soft grass, light and shade, and nothing stands on it. No fence, no posts, no wires, no vineyard, no net, no fields, no road, no houses, no trees, no people, no flag, no trophy, no medal, no letters, no digits, no writing, no candle, no book, no crown.'
neg='fence, posts, wires, vineyard, net, fields, road, houses, trees'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("A regular grid","yes: "+str(C["columns"])+" by "+str(C["rows"])+" posts, with "+str(C["wires"])+" wires"),("Exactly one square of four wires is lit","yes: "+str(C["litWires"])+" wires")]
