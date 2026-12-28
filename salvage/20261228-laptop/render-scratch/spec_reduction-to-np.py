says='The theorem says: if A can be turned into B in polynomial time, and B is in NP, then A is in NP.'
stands={'the ribbon': 'a certificate that is too long', 'the brass mark': 'the length that the checker of B allows', 'the scissors': 'the certificate is cut to that length', 'the slot in the wall': 'the checker of B; it sees no more than the length allowed'}
source=['lean/LeanBoard/Statements/ReductionToNP.lean', 'lean/explain/reduction-to-np.md', 'tools/figures/reduction-to-np-cut.lua']
counts={'ribbons': 1, 'marks': 1, 'scissors': 1, 'slots': 1, 'tlatoani': 1, 'macron': 1, 'digits': 0}
check='Lay the overlay over the painting. A second ribbon, or a painted mark beside the exact one, rejects the candidate. Nothing may suggest that P versus NP is settled.'
over='the ribbon with its dots, the mark, the blades with their pivot, and the slot'
limits='One sees the blades from above, so their opening is small in the picture. The slot looks shorter than the part of the ribbon because it is further away.'
prompt='Setting: the packing end of a greenhouse post room on a windy afternoon, quick changing light. On the cream wall is one long narrow empty brass frame. In front stands one long wooden cutting table. Behind the table at the right stands the pink axolotl exactly as drawn in picture 1: smooth round head, three long soft feathery coral gills with frilled edges on each side, small friendly eyebrows, rosy cheeks, a gentle smile, its tail is hidden behind the table, and it wears a loose cream tunic with teal stepped trim; one hand reaches down to the table. On the table near the middle stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; it holds two red ring handles in front of it with both hands. The table is empty but for two small wooden blocks. No ribbon, no paper, no cloth, no ruler, no knife, no envelope, no writing, no candle, no book, no crown.'
neg='ribbon, paper, cloth, ruler, knife, envelope, open door, trophy'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("One ribbon and one mark","yes"),("The scissors are at the mark","yes: both blades lie exactly in the plane of the mark"),
 ("The ribbon reaches beyond the mark, and both its ends can be seen",f"yes: it is {C['ribbonLength']} long, and the mark is at {C['fromTheEndToTheMark']}. The slot in the wall is as wide as the part up to the mark: {C['slotWidth']}")]
