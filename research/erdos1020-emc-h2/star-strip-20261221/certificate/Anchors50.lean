import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert50 : Chain 50 2 :=
  @Chain.more 50 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 50 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 50 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 50 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 50 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 50 54 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 50 129 407 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 50 408 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert51 : Chain 51 2 :=
  @Chain.more 51 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 51 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 51 5 8 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 51 9 17 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 51 18 37 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 51 38 82 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 51 83 204 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 51 205 721 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 51 722 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert52 : Chain 52 2 :=
  @Chain.more 52 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 52 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 52 5 8 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 52 9 17 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 52 18 36 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 52 37 79 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 52 80 179 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 52 180 481 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 52 482 2633 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 52 2634 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert53 : Chain 53 2 :=
  @Chain.more 53 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 53 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 53 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 53 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 53 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 53 51 117 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 53 118 338 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 53 339 3536 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 53 3537 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert54 : Chain 54 2 :=
  @Chain.more 54 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 54 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 54 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 54 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 54 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 54 41 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 54 90 207 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 54 208 610 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 54 611 14225 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 54 14226 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert55 : Chain 55 2 :=
  @Chain.more 55 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 55 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 55 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 55 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 55 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 55 43 97 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 55 98 268 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 55 269 1689 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 55 1690 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert56 : Chain 56 2 :=
  @Chain.more 56 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 56 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 56 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 56 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 56 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 56 51 113 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 56 114 276 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 56 277 993 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 56 994 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert57 : Chain 57 2 :=
  @Chain.more 57 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 57 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 57 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 57 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 57 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 57 42 94 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 57 95 252 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 57 253 1381 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 57 1382 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert58 : Chain 58 2 :=
  @Chain.more 58 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 58 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 58 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 58 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 58 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 58 42 88 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 58 89 209 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 58 210 607 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 58 608 10000 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 58 10001 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert59 : Chain 59 2 :=
  @Chain.more 59 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 59 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 59 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 59 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 59 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 59 51 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 59 119 327 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 59 328 2711 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 59 2712 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain50_59 (s : Nat) (ha : 50 ≤ s) (hb : s ≤ 59) : Chain s 2 := by
  rcases (show s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert50
  · exact h.symm ▸ cert51
  · exact h.symm ▸ cert52
  · exact h.symm ▸ cert53
  · exact h.symm ▸ cert54
  · exact h.symm ▸ cert55
  · exact h.symm ▸ cert56
  · exact h.symm ▸ cert57
  · exact h.symm ▸ cert58
  · exact h.symm ▸ cert59

end E1020
