says='The question of the page: does a smooth flow stay smooth for all time? The picture shows a question and not an answer.'
stands={'the river': 'a flow', 'the haze': 'what the picture leaves open'}
source=['site/millennium/navier-stokes/index.html']
counts={'rivers': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. In the haze there must be nothing: no water, no fall, no rocks, no light and no bridge.'
over='the river between the wall and the haze; it fades out at both ends'
limits='The layer keeps at least 40 pixels from both friends, the telescope and the spyglass (measured: gapToTheFriends_px). The near part of the river belongs to the painter: it must reach the wall at the same place and with the same width. In the layout the haze stands as flat sheets, which must not become mountains. The caption must not say how the river goes on, and also not that nobody knows it: the page reports claims that are not checked.'
prompt='Setting: a lookout at the edge of a garden, in very clear air in the late afternoon. In front is a plain sandy terrace and a low wall of pale stone. At the left on the terrace stands the pink axolotl exactly as drawn in picture 1: smooth round head, long soft feathery coral gills with frilled edges, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a closed travel satchel; it is seen from the side and looks through a brass telescope on a wooden stand. On the wall at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, cyan eyes and one antenna; it looks out into the distance through a small brass spyglass. Beyond the wall, far below, lies a wide green land with a soft round hill at each side. In the middle a blue river begins right behind the wall and runs away from us, and behind it one broad bank of soft white haze lies low on the land, hides everything and melts into the sky. The haze is soft and has no edges. No lake, no sea, no waterfall, no mountains, no bridge, no road, no houses, no people, no flag, no trophy, no medal, no letters, no digits, no writing, no candle, no book, no crown.'
neg='lake, sea, waterfall, mountains, bridge, road, houses'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The river is far and unbroken where it can be seen","yes, one ribbon"),("The haze hides the rest: neither calm water nor a fall is shown there","yes: the river takes the tone of the haze and is gone before one sees an end")]
