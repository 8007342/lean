says='Step 3 of the page: a machine writes at most a fixed number of symbols in each step, so a quick translator writes a text that is not too long.'
stands={'one press of the punch': 'one step of the machine', 'two holes': 'the most that this machine writes in one step', 'the card with three flowers': 'the question that is translated'}
source=['lean/LeanBoard/Statements/ReductionToP.lean', 'lean/explain/reduction-to-p.md']
counts={'groups': 3, 'holesInAGroup': 2, 'strips': 1, 'cards': 1, 'flowersOnTheCard': 3, 'macron': 1, 'tlatoani': 0, 'digits': 0}
check='Lay the overlay over the painting. Painted holes, a second strip or a second card reject the candidate.'
over='the strip, its six holes, and the card with its flowers'
limits='The punch is painted. It has to stay behind the strip.'
prompt='Setting: a close view of a wooden desk in a greenhouse post room on a rainy morning, a plain petrol teal wall behind it. On the desk stands one small brass hand punch with a dark wooden knob. Right of it stands the small cream robot exactly as drawn in picture 1, with a dark screen face, two cyan eyes and one antenna; one hand is on the knob. The rest of the desk is smooth and empty. No other figure, no paper, no strip, no card, no flowers, no coins, no envelope, no writing, no candle, no book, no crown.'
neg='axolotl, paper, strip, card, flowers, coins, envelope, buttons'
checked='The overlay on layout-bare.webp gives layout.webp back.'
def must(C):
    s=C["seen"]
    return [("Three groups of holes, the same number in each",f"yes: {C['groups']} groups with {C['holesInEachGroup']} holes each"),("The strip ends inside the picture","yes, with both ends")]
