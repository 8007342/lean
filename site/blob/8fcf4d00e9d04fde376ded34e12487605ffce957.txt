import LeanBoard.Proofs.Erdos835Known.Checker

/-!
Two disjoint Steiner systems `S(5, 6, 12)` cannot exchange the left half with relative cycle
type 3+3. Paper proof: a finite refutation tree, found by a Rust search and checked by the kernel
(`refute` in `Checker`). The left half is the mask 63; the 6 starting blocks of `D` and of `E`
are the sets `exch` named in the hypotheses, written as masks.
-/

open Finset

namespace Erdos835

/-- The refutation tree. -/
def cert33 : Cert :=
  (.split true 2620 (.split true 1148 (.split true 1181 (.split true 2141 (.split true 350
  (.split true 1820 (.split true 2460 (.split true 3102 (.split true 1307 (.split true 1716
  (.split true 1622 (.split true 732 (.split true 500 (.split true 2841 (.split true 2203 (.split
  true 3129 (.split true 1242 (.split true 2296 (.split true 1594 (.split true 473 (.split false
  2618 (.split false 2169 (.split false 1593 (.split false 2713 (.split false 1433 (.done false
  3097) (.done false 409)) (.done false 2585)) (.done false 1081)) (.done false 2105)) (.split
  false 698 (.split false 3130 (.split false 2364 (.done false 2232) (.done false 2108)) (.done
  false 1082)) (.done false 570))) (.done true 472)) (.done true 1592)) (.done true 2264)) (.done
  true 1114)) (.done true 3097)) (.done true 155)) (.done true 2329)) (.done true 436)) (.done
  true 668)) (.done true 1558)) (.done true 1588)) (.done true 1051)) (.done true 2078)) (.done
  true 412)) (.done true 1564)) (.done true 94)) (.done true 93)) (.split true 3101 (.split true
  221 (.split true 2233 (.split true 1593 (.split true 1197 (.split true 826 (.split true 2460
  (.split true 630 (.split true 760 (.split true 489 (.split true 1464 (.split true 921 (.split
  true 621 (.split true 399 (.split true 2424 (.split true 366 (.split true 1310 (.split true
  2830 (.split true 2142 (.split true 918 (.split true 343 (.split true 683 (.split true 1179
  (.split true 231 (.split false 1111 (.split false 1563 (.split false 407 (.split false 219
  (.split false 2219 (.done false 167) (.done false 171)) (.done false 155)) (.done false 151))
  (.done false 1051)) (.split false 215 (.split false 655 (.done false 155) (.done false 143))
  (.done false 87))) (.done true 103)) (.done true 155)) (.done true 171)) (.done true 342))
  (.done true 790)) (.done true 2078)) (.done true 782)) (.done true 286)) (.done true 364))
  (.done true 2168)) (.done true 143)) (.done true 557)) (.done true 920)) (.done true 1208))
  (.done true 233)) (.done true 632)) (.done true 566)) (.done true 2204)) (.done true 570))
  (.done true 1069)) (.done true 569)) (.done true 2105)) (.done true 93)) (.done true 1053)))
  (.done true 124)) (.split true 3132 (.split true 636 (.split false 2620 (.split false 1340
  (.split true 2362 (.split true 1594 (.split true 814 (.split false 686 (.done false 570) (.done
  false 558)) (.done true 558)) (.done true 570)) (.split true 2618 (.split true 1338 (.split
  true 952 (.split true 1593 (.split false 888 (.done false 569) (.done false 824)) (.done true
  1592)) (.done true 824)) (.done true 314)) (.done true 2106))) (.done false 316)) (.split false
  2364 (.split false 1596 (.split true 2618 (.split true 1338 (.split true 1118 (.split true 2334
  (.split true 2266 (.split true 476 (.split true 2141 (.split true 2716 (.split false 2652
  (.split false 3228 (.done false 220) (.done false 2204)) (.done false 2588)) (.done true 2204))
  (.done true 2140)) (.done true 348)) (.done true 2138)) (.done true 2078)) (.done true 1054))
  (.done true 314)) (.split true 2362 (.split true 2142 (.split true 2205 (.split true 1594
  (.split true 2617 (.split true 952 (.split false 888 (.done false 569) (.done false 824))
  (.done true 824)) (.done true 2105)) (.done true 1082)) (.done true 2077)) (.done true 2078))
  (.done true 2106))) (.done false 1084)) (.done false 2108))) (.done true 124)) (.split true
  2172 (.split true 1596 (.split true 3252 (.split true 3372 (.split true 2613 (.split true 2358
  (.split true 630 (.split true 245 (.split true 814 (.split true 1396 (.split true 359 (.split
  true 2732 (.split true 2227 (.split true 1446 (.split true 492 (.split true 679 (.split true
  621 (.split true 3622 (.split true 1579 (.split true 2469 (.split true 1251 (.split true 1197
  (.split true 3129 (.split true 427 (.split true 2488 (.split true 888 (.split true 3242 (.split
  true 1179 (.split true 2618 (.split false 1340 (.split false 2620 (.split false 952 (.split
  false 1594 (.split false 1115 (.done false 1081) (.done false 1051)) (.done false 570)) (.done
  false 824)) (.done false 2108)) (.split false 3132 (.split false 2234 (.done false 2102) (.done
  false 2106)) (.done false 1084))) (.done true 2616)) (.done true 1163)) (.done true 3234))
  (.done true 376)) (.done true 2472)) (.done true 419)) (.done true 1081)) (.done true 1069))
  (.done true 227)) (.done true 421)) (.done true 555)) (.done true 1574)) (.done true 620))
  (.done true 551)) (.done true 364)) (.done true 422)) (.done true 2099)) (.done true 2604))
  (.done true 103)) (.done true 372)) (.done true 558)) (.done true 181)) (.done true 566))
  (.done true 2102)) (.done true 2101)) (.done true 3116)) (.split true 3380 (.split true 1268
  (.split true 629 (.split true 2229 (.split true 497 (.split true 1841 (.split true 374 (.split
  true 3185 (.split true 1400 (.split true 2614 (.split true 2928 (.split true 691 (.split true
  1650 (.split true 1458 (.split true 2355 (.split true 3603 (.split true 726 (.split true 760
  (.split true 3222 (.split true 1814 (.split true 807 (.split true 1690 (.split true 1702
  (.split true 2488 (.split true 3760 (.split true 948 (.split true 2962 (.split true 2977
  (.split true 3621 (.split true 873 (.split true 2617 (.split true 3244 (.split false 2620
  (.split false 1340 (.split false 2424 (.split false 2460 (.split false 1272 (.split false 1708
  (.split false 732 (.done false 692) (.done false 220)) (.done false 1196)) (.done false 248))
  (.done false 2332)) (.done false 2360)) (.done false 1084)) (.split false 828 (.split false
  3132 (.split false 2424 (.done false 2105) (.done false 2360)) (.done false 2108)) (.done false
  572))) (.done true 3236)) (.done true 2601)) (.done true 809)) (.done true 1573)) (.done true
  2976)) (.done true 914)) (.done true 944)) (.done true 1712)) (.done true 2360)) (.done true
  678)) (.done true 1562)) (.done true 551)) (.done true 790)) (.done true 1174)) (.done true
  752)) (.done true 598)) (.done true 1555)) (.done true 2353)) (.done true 1330)) (.done true
  1648)) (.done true 563)) (.done true 2416)) (.done true 2612)) (.done true 1144)) (.done true
  1137)) (.done true 118)) (.done true 1329)) (.done true 241)) (.done true 2101)) (.done true
  117)) (.done true 1140)) (.done true 3124))) (.done true 572)) (.done true 2108))))

theorem cert33_ok : refute (6 + 6) 6 [126, 189, 315, 567, 1071, 2079]
    [190, 317, 123, 1079, 2095, 543] cert33 = true := by
  decide +kernel

theorem no_type33 {D E : Finset (Fin (6 + 6)) → Prop} (hD : IsDesign (6 + 6) 6 D)
    (hE : IsDesign (6 + 6) 6 E) (hDE : ∀ B, D B → ¬ E B) (h : ∀ i, D (exch 6 i i))
    (h' : ∀ i, E (exch 6 i ((![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) i))) : False := by
  refine refute_sound hD hE hDE _ _ _ ?_ ?_ cert33_ok
  · have key : ∀ m ∈ ([126, 189, 315, 567, 1071, 2079] : List ℕ), ∃ i, decode (6 + 6) m = exch 6 i i := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h i
  · have key : ∀ m ∈ ([190, 317, 123, 1079, 2095, 543] : List ℕ),
        ∃ i, decode (6 + 6) m = exch 6 i ((![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) i) := by
      decide +kernel
    intro m hm
    obtain ⟨i, hi⟩ := key m hm
    exact hi ▸ h' i

end Erdos835
