import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert80 : Chain 80 2 :=
  @Chain.more 80 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 80 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 80 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 80 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 80 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 80 54 124 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 80 125 348 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 80 349 2373 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 80 2374 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert81 : Chain 81 2 :=
  @Chain.more 81 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 81 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 81 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 81 10 20 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 81 21 44 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 81 45 102 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 81 103 280 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 81 281 1958 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 81 1959 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert82 : Chain 82 2 :=
  @Chain.more 82 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 82 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 82 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 82 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 82 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 82 43 99 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 82 100 289 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 82 290 4389 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 82 4390 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert83 : Chain 83 2 :=
  @Chain.more 83 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 83 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 83 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 83 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 83 25 51 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 83 52 112 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 83 113 279 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 83 280 949 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 83 950 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert84 : Chain 84 2 :=
  @Chain.more 84 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 84 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 84 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 84 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 84 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 84 42 91 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 84 92 228 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 84 229 839 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 84 840 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert85 : Chain 85 2 :=
  @Chain.more 85 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 85 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 85 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 85 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 85 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 85 42 94 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 85 95 247 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 85 248 1154 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 85 1155 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert86 : Chain 86 2 :=
  @Chain.more 86 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 86 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 86 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 86 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 86 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 86 55 132 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 86 133 428 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 86 429 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert87 : Chain 87 2 :=
  @Chain.more 87 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 87 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 87 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 87 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 87 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 87 42 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 87 90 204 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 87 205 544 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 87 545 3070 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 87 3071 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert88 : Chain 88 2 :=
  @Chain.more 88 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 88 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 88 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 88 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 88 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 88 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 88 91 215 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 88 216 662 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 88 663 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert89 : Chain 89 2 :=
  @Chain.more 89 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 89 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 89 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 89 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 89 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 89 53 120 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 89 121 323 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 89 324 1798 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 89 1799 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain80_89 (s : Nat) (ha : 80 ≤ s) (hb : s ≤ 89) : Chain s 2 := by
  rcases (show s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert80
  · exact h.symm ▸ cert81
  · exact h.symm ▸ cert82
  · exact h.symm ▸ cert83
  · exact h.symm ▸ cert84
  · exact h.symm ▸ cert85
  · exact h.symm ▸ cert86
  · exact h.symm ▸ cert87
  · exact h.symm ▸ cert88
  · exact h.symm ▸ cert89

end E1020
