says='Step 3 of the page: a strip that is four stones wide has all shades equally often. So only the corner matters that is left over.'
stands={'the four shades': 'the four colours of the proof', 'the corner': 's = 2 rows and t = 2 columns'}
source=['lean/explain/bar-tiling.md', 'lean/figures/bar-tiling-corner.html', 'lean/art/tools/blockout_bar_tiling.py']
counts={'stones': 36, 'stonesOfTheCorner': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: all 36 stones and their shades are in it.'
over='all 36 stones'
limits='This is the proof by colours. The theorem on the board has another proof, with arrows.'
prompt='Setting: a courtyard in warm low evening sun with a plain sandy ground without any pattern, and behind it a cream wall with a terracotta foot. Far back near the wall, left of the middle, stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, one tail, and a loose cream tunic with teal stepped trim; both arms hang down. Beside it, right of the middle, also far back near the wall, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna, and both arms hang down. The whole ground in front of them is empty. The axolotl has exactly one tail: it lies on the left side of the picture, left of the body, and its tip points up; on the other side of the body there is no tail. No tiles, no stones, no board, no blocks, no bars, no net, no writing, no candle, no book, no crown.'
neg='tiles, stones, board, blocks, bars, net'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The corner has 2 by 2 stones, with two stones of one shade on its diagonal","yes"),("The fourth shade is missing","yes: the corner has "+", ".join(map(str,C["shades"]["corner"]))+" stones of the four shades"),("One strip has 6 by 4 stones, the other 4 by 2","yes, and in each strip all four shades are equally frequent: "+str(C["shades"]["right"][0])+" and "+str(C["shades"]["front"][0])+" of each")]
