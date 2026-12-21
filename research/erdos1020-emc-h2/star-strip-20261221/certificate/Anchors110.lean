import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert110 : Chain 110 2 :=
  @Chain.more 110 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 110 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 110 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 110 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 110 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 110 54 127 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 110 128 388 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 110 389 52131 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 110 52132 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert111 : Chain 111 2 :=
  @Chain.more 111 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 111 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 111 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 111 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 111 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 111 54 130 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 111 131 421 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 111 422 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert112 : Chain 112 2 :=
  @Chain.more 112 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 112 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 112 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 112 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 112 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 112 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 112 88 200 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 112 201 521 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 112 522 2492 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 112 2493 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert113 : Chain 113 2 :=
  @Chain.more 113 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 113 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 113 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 113 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 113 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 113 41 88 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 113 89 208 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 113 209 586 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 113 587 5377 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 113 5378 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert114 : Chain 114 2 :=
  @Chain.more 114 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 114 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 114 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 114 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 114 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 114 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 114 119 298 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 114 299 1154 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 114 1155 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert115 : Chain 115 2 :=
  @Chain.more 115 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 115 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 115 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 115 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 115 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 115 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 115 93 228 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 115 229 805 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 115 806 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert116 : Chain 116 2 :=
  @Chain.more 116 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 116 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 116 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 116 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 116 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 116 54 123 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 116 124 339 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 116 340 2256 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 116 2257 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert117 : Chain 117 2 :=
  @Chain.more 117 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 117 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 117 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 117 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 117 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 117 54 125 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 117 126 363 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 117 364 3914 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 117 3915 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert118 : Chain 118 2 :=
  @Chain.more 118 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 118 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 118 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 118 10 20 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 118 21 44 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 118 45 102 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 118 103 283 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 118 284 1874 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 118 1875 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert119 : Chain 119 2 :=
  @Chain.more 119 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 119 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 119 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 119 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 119 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 119 54 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 119 129 405 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 119 406 (by decide) (by unfold infiniteCheck; decide))))))))

theorem chain110_119 (s : Nat) (ha : 110 ≤ s) (hb : s ≤ 119) : Chain s 2 := by
  rcases (show s = 110 ∨ s = 111 ∨ s = 112 ∨ s = 113 ∨ s = 114 ∨ s = 115 ∨ s = 116 ∨ s = 117 ∨ s = 118 ∨ s = 119 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert110
  · exact h.symm ▸ cert111
  · exact h.symm ▸ cert112
  · exact h.symm ▸ cert113
  · exact h.symm ▸ cert114
  · exact h.symm ▸ cert115
  · exact h.symm ▸ cert116
  · exact h.symm ▸ cert117
  · exact h.symm ▸ cert118
  · exact h.symm ▸ cert119

end E1020
