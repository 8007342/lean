says='The theorem says: if A and B are in NP, then "A or B" and "A and B" are in NP too.'
stands={'the two brass doors': 'the checkers of A and of B', 'a note': 'a certificate', 'the flat and the round mark': 'the extra bit that says whose certificate it is', 'the box with two compartments': 'for "and" both certificates are there'}
source=['lean/LeanBoard/Statements/NPUnion.lean', 'lean/explain/np-union.md', 'tools/figures/np-union-hints.lua']
counts={'doors': 2, 'notes': 2, 'marks': 2, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third door, a third note, or writing on a note rejects the candidate. Nothing may suggest that P versus NP is settled.'
over='the two doors with their signs, and the two notes with their marks'
limits='In layout-bare the doors have no signs, and the box is empty.'
prompt='Setting: the parcel window of a greenhouse post room at night, warm lamp light inside. On the dark blue wall is one window with a wooden frame and a starry night sky at the left, and right of it two small plain brass doors side by side, both closed. In front stands one long wooden counter with one small open wooden box with two empty compartments. Behind the counter at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the table, and it wears a loose cream tunic with teal stepped trim under a night blue apron. On the counter at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it lifts a wooden stamp with brass ends. No paper in the box, no signs on the doors, no third door, no keyhole, no envelope, no writing, no candle, no book, no crown.'
neg='paper, envelope, signs on the doors, third door, keyhole, open door, ribbon, scissors'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two doors and two notes","yes"),("Each mark has the form of the sign on one door","yes: a flat bar and a round disc, each on one door and on one note, drawn by the same function"),("The two marks are different","yes, in form and in colour")]
