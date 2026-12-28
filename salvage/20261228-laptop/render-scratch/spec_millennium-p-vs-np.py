says='The question of the page: can every problem whose answers are quick to check also be solved quickly?'
stands={'the maze': 'a problem', 'a way through it': 'an answer: quick to check, once somebody shows it'}
source=['site/millennium/p-vs-np/index.html']
counts={'mazes': 1, 'gates': 2, 'markedPaths': 0, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. No footprints, thread or line may be on the paths.'
over='the maze: its hedges and its paths'
limits='The layer keeps at least 40 pixels from both friends, the telescope and the spyglass (measured: gapToTheFriends_px). The hill is for the painter; the whole maze must lie on its grass. In the layout at least 40 pixels of the hill are round the layer (measured: hillRoundTheLayer_px). A maze is a picture and not an example: a way through a maze like this one can be found quickly. The caption must say so, or must not say that this maze is hard. It must not say anything about the answer.'
prompt='Setting: a lookout at the edge of a garden, in very clear air in the late afternoon. In front is a plain sandy terrace and a low wall of pale stone. At the left on the terrace stands the pink axolotl exactly as drawn in picture 1: smooth round head, long soft feathery coral gills with frilled edges, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a closed travel satchel; it is seen from the side and looks through a brass telescope on a wooden stand. On the wall at the right stands the small cream robot exactly as drawn in picture 1, with a dark screen face, cyan eyes and one antenna; it looks out into the distance through a small brass spyglass. Beyond the wall, far below, lies a wide plain green land with one large grassy hill in the middle. Its broad smooth side leans towards us. The hill has soft grass, light and shade, and nothing stands on it. No maze, no hedges, no bushes, no paths, no road, no fields, no houses, no people, no flag, no trophy, no medal, no letters, no digits, no writing, no candle, no book, no crown.'
neg='maze, hedges, bushes, paths, road, fields, houses'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The maze is far and empty","yes"),("No path through it is marked","yes. The program only checks that every place can be reached: "+str(C["places"])+" places, "+str(C["hedges"])+" pieces of hedge and "+str(C["gates"])+" gates")]
