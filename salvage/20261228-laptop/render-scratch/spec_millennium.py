says='This page has no theorem of its own. It shows the seven Millennium problems from afar.'
stands={'the seven landmarks': 'the seven Millennium problems', 'the wall': 'the edge of the garden, that is, of what the site proves', 'the telescope': 'a view, not a way'}
source=['openspec/changes/proof-format/data/art-inventory.json']
counts={'landmarks': 7, 'telescopes': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. An eighth landmark, a road, a flag or a bridge rejects the candidate. One tail; the gills are seen from the side.'
over='the seven landmarks'
limits='The forms of the landmarks mean nothing: no form belongs to a certain problem.'
prompt='Setting: a lookout terrace at the edge of a garden in the clear late afternoon, warm light in front, and very clear cool air beyond. A low wall of pale stone runs across the picture. Beyond it lies a wide, empty, soft green land down to a flat blue horizon under a large pale sky. In front of the wall stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, exactly one tail, and a loose cream tunic with teal stepped trim and a closed canvas satchel; it is seen from the side and looks out over the wall to the right. Right of it stands one brass telescope on a wooden tripod. On the wall stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, turned away from us, with a small brass spyglass. No buildings, no towers, no mountains, no road, no bridge, no flags on the horizon, no writing, no candle, no book, no crown.'
neg='buildings, towers, mountains, road, bridge, flags, ships, trophy'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Seven landmarks, all far",f"yes: {C['landmarks']}, all on the horizon and all seen in full. They have about the same height and the same colour, so none is more than the others"),
 ("Both friends are on the garden side of the wall","yes: Tlatoāni stands before the wall, and Mācron on top of it, as the inventory says")]
