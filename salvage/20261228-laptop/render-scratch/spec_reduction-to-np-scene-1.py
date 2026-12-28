says='Step 4 of the page: a certificate that is not too long is not changed. One that is too long is cut to the length allowed.'
stands={'the short ribbon': 'a certificate within the limit', 'the long ribbon in two pieces': 'a certificate that is cut', 'the brass mark': 'the limit'}
source=['lean/LeanBoard/Statements/ReductionToNP.lean', 'lean/explain/reduction-to-np.md', 'tools/figures/reduction-to-np-cut.lua']
counts={'ribbons': 2, 'piecesOfTheFirst': 1, 'piecesOfTheSecond': 2, 'marks': 1, 'macron': 1, 'tlatoani': 0, 'digits': 0}
check='Lay the overlay over the painting. A painted ribbon beside the exact ones rejects the candidate.'
over='the three pieces of ribbon with their dots, and the mark'
limits='Both ribbons begin on the same line at the left; perspective moves the nearer one a little to the left in the picture.'
prompt='Setting: a close view of a wide wooden cutting table in a greenhouse post room on a windy afternoon, a plain cream wall behind it. At the right on the table stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; in one hand it holds open steel scissors with red ring handles. The rest of the table is smooth and empty. No other figure, no ribbon, no paper, no cloth, no ruler, no line on the table, no writing, no candle, no book, no crown.'
neg='axolotl, ribbon, paper, cloth, ruler, line, knife'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("The first ribbon has no cut","yes: it is one piece, and it ends before the mark"),("The second is cut at the mark","yes, exactly at the middle of the mark"),
 ("The kept part is as long as the way to the mark",f"yes: both are {C['wayToTheMark']}; the rest is {C['rest']} long and lies apart")]
