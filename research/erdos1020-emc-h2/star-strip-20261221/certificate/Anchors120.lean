import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert120 : Chain 120 2 :=
  @Chain.more 120 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 120 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 120 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 120 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 120 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 120 50 107 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 120 108 244 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 120 245 651 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 120 652 3328 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 120 3329 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert121 : Chain 121 2 :=
  @Chain.more 121 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 121 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 121 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 121 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 121 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 121 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 121 88 200 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 121 201 535 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 121 536 2789 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 121 2790 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert122 : Chain 122 2 :=
  @Chain.more 122 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 122 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 122 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 122 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 122 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 122 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 122 91 212 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 122 213 609 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 122 610 6594 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 122 6595 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert123 : Chain 123 2 :=
  @Chain.more 123 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 123 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 123 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 123 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 123 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 123 53 117 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 123 118 296 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 123 297 1133 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 123 1134 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert124 : Chain 124 2 :=
  @Chain.more 124 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 124 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 124 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 124 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 124 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 124 42 91 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 124 92 226 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 124 227 769 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 124 770 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert125 : Chain 125 2 :=
  @Chain.more 125 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 125 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 125 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 125 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 125 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 125 54 124 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 125 125 341 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 125 342 2110 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 125 2111 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert126 : Chain 126 2 :=
  @Chain.more 126 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 126 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 126 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 126 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 126 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 126 54 124 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 126 125 353 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 126 354 2927 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 126 2928 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert127 : Chain 127 2 :=
  @Chain.more 127 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 127 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 127 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 127 10 20 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 127 21 44 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 127 45 103 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 127 104 279 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 127 280 1640 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 127 1641 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert128 : Chain 128 2 :=
  @Chain.more 128 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 128 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 128 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 128 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 128 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 128 55 130 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 128 131 402 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 128 403 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert129 : Chain 129 2 :=
  @Chain.more 129 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 129 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 129 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 129 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 129 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 129 54 129 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 129 130 413 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 129 414 (by decide) (by unfold infiniteCheck; decide))))))))

theorem chain120_129 (s : Nat) (ha : 120 ≤ s) (hb : s ≤ 129) : Chain s 2 := by
  rcases (show s = 120 ∨ s = 121 ∨ s = 122 ∨ s = 123 ∨ s = 124 ∨ s = 125 ∨ s = 126 ∨ s = 127 ∨ s = 128 ∨ s = 129 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert120
  · exact h.symm ▸ cert121
  · exact h.symm ▸ cert122
  · exact h.symm ▸ cert123
  · exact h.symm ▸ cert124
  · exact h.symm ▸ cert125
  · exact h.symm ▸ cert126
  · exact h.symm ▸ cert127
  · exact h.symm ▸ cert128
  · exact h.symm ▸ cert129

end E1020
