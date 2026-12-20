import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert140 : Chain 140 2 :=
  @Chain.more 140 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 140 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 140 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 140 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 140 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 140 54 127 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 140 128 391 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 140 392 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert141 : Chain 141 2 :=
  @Chain.more 141 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 141 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 141 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 141 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 141 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 141 54 129 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 141 130 416 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 141 417 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert142 : Chain 142 2 :=
  @Chain.more 142 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 142 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 142 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 142 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 142 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 142 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 142 88 197 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 142 198 494 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 142 495 1826 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 142 1827 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert143 : Chain 143 2 :=
  @Chain.more 143 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 143 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 143 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 143 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 143 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 143 42 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 143 90 202 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 143 203 534 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 143 535 2521 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 143 2522 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert144 : Chain 144 2 :=
  @Chain.more 144 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 144 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 144 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 144 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 144 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 144 51 111 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 144 112 267 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 144 268 807 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 144 808 40723 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 144 40724 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert145 : Chain 145 2 :=
  @Chain.more 145 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 145 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 145 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 145 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 145 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 145 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 145 91 212 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 145 213 610 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 145 611 7106 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 145 7107 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert146 : Chain 146 2 :=
  @Chain.more 146 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 146 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 146 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 146 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 146 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 146 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 146 91 214 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 146 215 656 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 146 657 48738 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 146 48739 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert147 : Chain 147 2 :=
  @Chain.more 147 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 147 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 147 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 147 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 147 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 147 51 113 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 147 114 289 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 147 290 1144 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 147 1145 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert148 : Chain 148 2 :=
  @Chain.more 148 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 148 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 148 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 148 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 148 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 148 53 120 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 148 121 318 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 148 319 1516 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 148 1517 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert149 : Chain 149 2 :=
  @Chain.more 149 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 149 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 149 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 149 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 149 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 149 42 93 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 149 94 234 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 149 235 869 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 149 870 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain140_149 (s : Nat) (ha : 140 ≤ s) (hb : s ≤ 149) : Chain s 2 := by
  rcases (show s = 140 ∨ s = 141 ∨ s = 142 ∨ s = 143 ∨ s = 144 ∨ s = 145 ∨ s = 146 ∨ s = 147 ∨ s = 148 ∨ s = 149 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert140
  · exact h.symm ▸ cert141
  · exact h.symm ▸ cert142
  · exact h.symm ▸ cert143
  · exact h.symm ▸ cert144
  · exact h.symm ▸ cert145
  · exact h.symm ▸ cert146
  · exact h.symm ▸ cert147
  · exact h.symm ▸ cert148
  · exact h.symm ▸ cert149

end E1020
