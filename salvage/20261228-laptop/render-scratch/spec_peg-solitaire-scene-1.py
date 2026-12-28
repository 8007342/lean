says='Step 7 of the page: the last peg can stand in five holes, and in no other.'
stands={'the marble in the middle': 'the end of the game of the page', 'the four hollows with a light ring': 'the other four places where the last marble can stand', 'the full pouch': 'the 31 marbles that were taken away'}
source=['lean/LeanBoard/Statements/PegSolitaire.lean', 'lean/explain/peg-solitaire.md', 'tools/figures/peg-solitaire-five.lua']
counts={'hollows': 33, 'marblesOnTheBoard': 1, 'litHollows': 4, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second marble on the stone, or a fifth light ring, rejects the candidate.'
over='the 33 hollows, the four rings and the marble'
limits='One sees only four marbles in the pouch; the others are under them. Mācron is seen from above, so his antenna is only a dot. The tail is hidden behind the rim.'
prompt='Setting: seen from above, the broad smooth violet grey stone rim of a dry round fountain at blue hour, deep blue evening light. At the right stands one small dark iron lantern with warm yellow glass. In the dry basin behind the rim stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden, and it wears a violet shawl with a grey fringe; with both hands it holds an open brown pouch full of blue glass marbles. On the rim at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna. The stone is smooth and empty. No holes in the stone, no marbles on the stone, no coins, no plates, no rings, no writing, no candle, no book, no crown.'
neg='holes in the stone, marbles on the stone, coins, plates, rings, chessboard'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One marble only, in the hollow (3, 3)","yes"),("The four shining hollows are (0, 3), (6, 3), (3, 0) and (3, 6)","yes: "+", ".join(str(tuple(h)) for h in C["lit"])+". The program finds them itself from the two colourings")]
