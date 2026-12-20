import LeanBoard.Proofs.Erdos835Known.Checker

/-!
Two disjoint Steiner systems `S(5, 6, 12)` cannot exchange the left half with relative cycle
type 4+2. Paper proof: a finite refutation tree, found by a Rust search and checked by the kernel
(`refute` in `Checker`). The left half is the mask 63; the 6 starting blocks of `D` and of `E`
are the sets `exch` named in the hypotheses, written as masks.
-/

open Finset

namespace Erdos835

/-- The refutation tree. -/
def cert42 : Cert :=
  (.split true 1334 (.split true 2614 (.split false 1206 (.split false 2358 (.split true 1589
  (.split true 2229 (.split true 1268 (.split true 2420 (.split true 1429 (.split true 663
  (.split true 636 (.split true 807 (.split true 1191 (.split true 1582 (.split true 3174 (.split
  true 742 (.split false 3622 (.split false 1382 (.done false 614) (.done false 1126)) (.done
  false 3110)) (.done true 614)) (.done true 3110)) (.done true 558)) (.done true 167)) (.done
  true 551)) (.done true 628)) (.done true 151)) (.done true 1173)) (.done true 2356)) (.done
  true 1204)) (.done true 2101)) (.split true 693 (.split true 3125 (.split true 1268 (.split
  true 1596 (.split true 1134 (.split true 2484 (.split true 1429 (.split false 2165 (.split true
  884 (.split true 3238 (.split true 1956 (.split false 1333 (.split true 1381 (.split true 3684
  (.split true 3372 (.split true 2853 (.split true 621 (.split false 2215 (.split false 365
  (.done false 2341) (.done false 109)) (.done false 2087)) (.done true 613)) (.done true 2852))
  (.done true 1324)) (.done true 1636)) (.done true 1317)) (.done false 1077)) (.done true 1700))
  (.done true 3110)) (.done true 820)) (.done false 2101)) (.done true 1173)) (.done true 436))
  (.done true 1070)) (.done true 1084)) (.done true 1204)) (.done true 2101)) (.done true 565)))
  (.done false 310)) (.split false 3126 (.split false 438 (.split true 2172 (.split true 2334
  (.split true 2199 (.split true 606 (.split true 3158 (.split true 791 (.split true 2484 (.split
  true 423 (.split true 470 (.split true 2406 (.split true 2631 (.split true 814 (.split false
  2350 (.split true 2254 (.split false 686 (.split false 1182 (.done false 2190) (.done false
  158)) (.done false 558)) (.done true 2246)) (.done false 302)) (.done true 806)) (.done true
  2119)) (.done true 2342)) (.done true 214)) (.done true 295)) (.done true 2356)) (.done true
  535)) (.done true 3094)) (.done true 542)) (.done true 2071)) (.done true 2078)) (.split true
  3132 (.split true 636 (.split true 1268 (.split false 1716 (.split true 798 (.split false 1340
  (.done false 286) (.done false 1084)) (.done true 542)) (.done false 1204)) (.done true 1140))
  (.done true 572)) (.done true 2108))) (.done false 182)) (.done false 1078))) (.done true 566))
  (.split true 2358 (.split true 1590 (.split true 1205 (.split true 2613 (.split true 2292
  (.split true 2199 (.split true 3158 (.split true 948 (.split true 1319 (.split true 1430
  (.split true 679 (.split true 726 (.split true 1134 (.split true 350 (.split true 2141 (.split
  true 219 (.split true 814 (.split true 1145 (.split true 3123 (.split true 2950 (.split true
  3342 (.split true 399 (.split false 335 (.split false 655 (.split false 2606 (.split false 1179
  (.split false 2443 (.done false 2318) (.done false 395)) (.done false 155)) (.done false 558))
  (.done false 143)) (.split false 783 (.split false 207 (.split false 1593 (.split false 2169
  (.split false 2227 (.split false 2603 (.done false 107) (.done false 2091)) (.done false 2099))
  (.done false 121)) (.split false 3129 (.split false 633 (.split false 2605 (.split false 686
  (.done false 555) (.done false 558)) (.done false 557)) (.done false 569)) (.done false 1081)))
  (.done false 143)) (.done false 271))) (.done true 398)) (.done true 2318)) (.done true 902))
  (.done true 2099)) (.done true 121)) (.done true 302)) (.done true 91)) (.done true 2077))
  (.done true 94)) (.done true 1070)) (.done true 662)) (.done true 551)) (.done true 1302))
  (.done true 1063)) (.done true 692)) (.done true 3094)) (.done true 2071)) (.done true 2228))
  (.done true 2101)) (.split true 3125 (.split true 693 (.split true 1148 (.split true 2292
  (.split true 2227 (.split true 1460 (.split true 1237 (.split true 1331 (.split true 378
  (.split true 1266 (.split true 2674 (.split true 884 (.split true 2169 (.split true 2865
  (.split true 3222 (.split true 3668 (.split true 3619 (.split true 219 (.split true 2514
  (.split true 2488 (.split true 3130 (.split true 760 (.split true 2769 (.split true 3858
  (.split true 946 (.split true 3473 (.split true 1683 (.split true 2583 (.split true 921 (.split
  true 605 (.split true 851 (.split true 407 (.split false 1145 (.split false 603 (.split false
  2617 (.split false 683 (.split false 888 (.split false 1689 (.done false 696) (.done false
  665)) (.done false 632)) (.done false 555)) (.done false 2105)) (.done false 91)) (.split false
  633 (.split false 1115 (.split false 349 (.split false 1303 (.split false 215 (.split false
  3603 (.done false 595) (.done false 1555)) (.done false 151)) (.done false 279)) (.done false
  93)) (.done false 91)) (.done false 121))) (.done true 403)) (.done true 595)) (.done true
  541)) (.done true 913)) (.done true 2579)) (.done true 1171)) (.done true 3472)) (.done true
  818)) (.done true 3602)) (.done true 2768)) (.done true 752)) (.done true 3122)) (.done true
  2480)) (.done true 2258)) (.done true 91)) (.done true 2595)) (.done true 1620)) (.done true
  1174)) (.done true 817)) (.done true 2168)) (.done true 820)) (.done true 626)) (.done true
  1202)) (.done true 314)) (.done true 307)) (.done true 1173)) (.done true 436)) (.done true
  2099)) (.done true 2228)) (.done true 1084)) (.done true 565)) (.done true 1077))) (.done true
  566)) (.split true 822 (.split true 3126 (.split true 1205 (.split true 2613 (.split true 1396
  (.split true 2484 (.split true 1596 (.split true 1133 (.split true 756 (.split true 2172
  (.split true 945 (.split true 1244 (.split true 1146 (.split true 888 (.split true 350 (.split
  true 2744 (.split true 3312 (.split true 3356 (.split true 2205 (.split true 2417 (.split true
  2227 (.split true 3244 (.split true 2590 (.split true 2860 (.split true 1714 (.split true 3129
  (.split true 2406 (.split true 2262 (.split true 3888 (.split true 1326 (.split true 2962
  (.split true 605 (.split true 423 (.split true 2851 (.split false 2163 (.split false 2617
  (.split false 1145 (.split false 373 (.done false 93) (.done false 117)) (.done false 121))
  (.done false 2105)) (.split false 3123 (.split false 243 (.split false 2215 (.split false 2403
  (.done false 103) (.done false 2339)) (.done false 167)) (.done false 115)) (.done false
  2099))) (.done true 2850)) (.done true 295)) (.done true 604)) (.done true 2706)) (.done true
  1324)) (.done true 2864)) (.done true 2198)) (.done true 2404)) (.done true 1081)) (.done true
  1586)) (.done true 2604)) (.done true 2078)) (.done true 3116)) (.done true 2226)) (.done true
  369)) (.done true 2204)) (.done true 3100)) (.done true 1264)) (.done true 696)) (.done true
  348)) (.done true 632)) (.done true 1144)) (.done true 1116)) (.done true 689)) (.done true
  2108)) (.done true 244)) (.done true 1069)) (.done true 1084)) (.done true 2356)) (.done true
  1332)) (.done true 565)) (.split true 1589 (.split true 679 (.split true 1319 (.split true 2662
  (.split true 1203 (.split true 1254 (.split true 1582 (.split true 1892 (.split true 3748
  (.split true 756 (.split true 2355 (.split true 1650 (.split true 407 (.split true 2738 (.split
  true 498 (.split false 3123 (.split false 243 (.split false 1394 (.split false 1206 (.done
  false 151) (.done false 1078)) (.done false 1138)) (.done false 115)) (.split false 1139
  (.split false 2227 (.split false 2358 (.split false 1206 (.split false 698 (.done false 242)
  (.done false 186)) (.done false 182)) (.done false 2102)) (.done false 2099)) (.done false
  1075))) (.done true 242)) (.done true 690)) (.done true 279)) (.done true 1586)) (.done true
  2099)) (.done true 692)) (.done true 3620)) (.done true 1636)) (.done true 1574)) (.done true
  1190)) (.done true 1075)) (.done true 2598)) (.done true 295)) (.done true 551)) (.done true
  1077))) (.done true 2102)) (.done true 310))))

theorem cert42_ok : refute (6 + 6) 6 [126, 189, 315, 567, 1071, 2079]
    [190, 317, 571, 119, 2095, 1055] cert42 = true := by
  decide +kernel

theorem no_type42 {D E : Finset (Fin (6 + 6)) → Prop} (hD : IsDesign (6 + 6) 6 D)
    (hE : IsDesign (6 + 6) 6 E) (hDE : ∀ B, D B → ¬ E B) (h : ∀ i, D (exch 6 i i))
    (h' : ∀ i, E (exch 6 i ((![1, 2, 3, 0, 5, 4] : Fin 6 → Fin 6) i))) : False := by
  refine refute_sound hD hE hDE _ _ _ ?_ ?_ cert42_ok
  · have key : ∀ m ∈ ([126, 189, 315, 567, 1071, 2079] : List ℕ), ∃ i, decode (6 + 6) m = exch 6 i i := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h i
  · have key : ∀ m ∈ ([190, 317, 571, 119, 2095, 1055] : List ℕ),
        ∃ i, decode (6 + 6) m = exch 6 i ((![1, 2, 3, 0, 5, 4] : Fin 6 → Fin 6) i) := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h' i

end Erdos835
