says='An outline: the moves are planned, and each still has to be played.'
stands={'the three cards': 'three planned steps', 'the white pieces on their first squares': 'nothing is played yet', 'the empty side': 'what we do not know'}
source=['site/centilean/index.html', 'lean/art/tools/blockout_centilean.py']
counts={'squares': 64, 'pieces': 16, 'cards': 3, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting: the board, all pieces and the cards are in it. The painted table must be empty, and nobody and nothing may be at the right of it but haze.'
over='the board with its 64 squares, the 16 white pieces and the three cards'
limits='A side of chess without an opponent is a picture, not a game. The page says itself where the comparison breaks.'
prompt='Setting: a greenhouse terrace of plain pale stone in bright haze, seen from above. At the right and behind there is only soft white fog. In the middle stands one large round plain wooden table with an empty top. Behind the table at the left stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, no tail is seen, for it is hidden behind the body, and a loose cream tunic with teal stepped trim. On the table at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; both arms hang down. Both look to the right. The table is empty. Nobody else, no chessboard, no chess pieces, no cards, no clock, no chair at the right, no letters, no digits, no writing, no candle, no book, no crown.'
neg='second person, chessboard, chess pieces, cards, clock, chair'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Exactly three plain cards","yes: on e4, f3 and c4"),("The three moves can be played","yes: "+", ".join(C["plan"])+", tried one after the other by the program"),("Nobody opposite","yes: both friends are on the side of the white pieces, and the other side is empty")]
