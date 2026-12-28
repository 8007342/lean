says='Step 2 of the page: the checker runs the answering machine as a part of itself, and does not look at the certificate.'
stands={'the large bead frame': 'the checker', 'the small bead frame inside it': 'the machine that answers'}
source=['lean/LeanBoard/Statements/PInNP.lean', 'lean/explain/p-in-np.md']
counts={'beadFrames': 2, 'beadsOfTheLarge': 21, 'beadsOfTheSmall': 18, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A third frame rejects the candidate.'
over='both frames with their wires and beads'
limits='The beads show no number that the page names. The post of the large frame hides a part of his left gills.'
prompt='Setting: an olive green desk in a greenhouse post room on a lamp-lit evening, a plain olive green wall behind it. Behind the desk at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the table, and it wears a loose cream tunic with teal stepped trim. On the desk at the left stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; one arm is stretched out to the side. The rest of the desk is smooth and empty. No abacus, no frame, no beads, no window, no envelope, no medal, no writing, no candle, no book, no crown.'
neg='abacus, frame, beads, window, envelope, medal'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Two bead frames, one fully inside the other","yes: the program checks all four sides of the small one against the large one")]
