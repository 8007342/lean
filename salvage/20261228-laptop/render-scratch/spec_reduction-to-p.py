says='The theorem says: if A can be turned into B in polynomial time, and B is in P, then A is in P.'
stands={'the card with three flowers': 'a question x of A', 'the punched strip': 'the question f(x) of B, with the same answer', 'the answering box': 'the machine for B', 'the slide': 'the two machines run one after the other'}
source=['lean/LeanBoard/Statements/ReductionToP.lean', 'lean/explain/reduction-to-p.md']
counts={'desks': 2, 'cards': 1, 'flowersOnTheCard': 3, 'strips': 1, 'tokens': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second strip, card or token rejects the candidate, and so does a strip that leaves the picture. Nothing may suggest that every question is easy.'
over='the strip with its holes, the card with its flowers, and the panel with the token'
limits='The holes have no code that can be read.'
prompt='Setting: the counter for foreign letters in a greenhouse post room on a rainy morning, soft grey light. On the petrol teal wall is one window with a wooden frame and wet grey panes. In front stand two small wooden desks, the left one higher and the right one lower, joined by one empty wooden slide with low rims. Behind the left desk stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the table, and it wears a loose cream tunic with teal stepped trim; one hand is on the desk. On the left desk, right of it, stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna with one hand on an upright brass punch. On the right desk stands one closed petrol teal box. No paper, no strip, no ribbon, no card, no flowers, no envelope, no screen on the box, no writing, no candle, no book, no crown.'
neg='paper, strip, ribbon, card, envelope, screen, green light, red light, beads'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two desks, one card, one strip","yes"),("The strip is longer than the card, and both its ends can be seen",f"yes: along its folds it is {C['lengthOfTheStrip']} long and the card {C['lengthOfTheCard']}; one end is under the punch, the other at the slot of the box"),
 ("Exactly one token is shown","yes, one green token"),("No letters or digits","yes: three flowers on the card, and holes in the strip")]
