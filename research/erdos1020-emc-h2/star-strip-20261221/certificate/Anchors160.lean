import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert160 : Chain 160 2 :=
  @Chain.more 160 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 160 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 160 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 160 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 160 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 160 51 111 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 160 112 269 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 160 270 868 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 160 869 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert161 : Chain 161 2 :=
  @Chain.more 161 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 161 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 161 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 161 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 161 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 161 42 91 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 161 92 217 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 161 218 659 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 161 660 29621 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 161 29622 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert162 : Chain 162 2 :=
  @Chain.more 162 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 162 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 162 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 162 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 162 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 162 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 162 119 299 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 162 300 1161 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 162 1162 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert163 : Chain 163 2 :=
  @Chain.more 163 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 163 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 163 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 163 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 163 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 163 53 119 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 163 120 308 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 163 309 1337 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 163 1338 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert164 : Chain 164 2 :=
  @Chain.more 164 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 164 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 164 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 164 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 164 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 164 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 164 93 230 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 164 231 815 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 164 816 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert165 : Chain 165 2 :=
  @Chain.more 165 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 165 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 165 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 165 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 165 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 165 53 120 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 165 121 325 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 165 326 1763 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 165 1764 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert166 : Chain 166 2 :=
  @Chain.more 166 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 166 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 166 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 166 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 166 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 166 53 121 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 166 122 335 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 166 336 2159 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 166 2160 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert167 : Chain 167 2 :=
  @Chain.more 167 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 167 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 167 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 167 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 167 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 167 43 96 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 167 97 252 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 167 253 1127 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 167 1128 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert168 : Chain 168 2 :=
  @Chain.more 168 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 168 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 168 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 168 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 168 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 168 54 125 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 168 126 364 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 168 365 4010 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 168 4011 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert169 : Chain 169 2 :=
  @Chain.more 169 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 169 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 169 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 169 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 169 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 169 54 127 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 169 128 378 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 169 379 7391 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 169 7392 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain160_169 (s : Nat) (ha : 160 ≤ s) (hb : s ≤ 169) : Chain s 2 := by
  rcases (show s = 160 ∨ s = 161 ∨ s = 162 ∨ s = 163 ∨ s = 164 ∨ s = 165 ∨ s = 166 ∨ s = 167 ∨ s = 168 ∨ s = 169 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert160
  · exact h.symm ▸ cert161
  · exact h.symm ▸ cert162
  · exact h.symm ▸ cert163
  · exact h.symm ▸ cert164
  · exact h.symm ▸ cert165
  · exact h.symm ▸ cert166
  · exact h.symm ▸ cert167
  · exact h.symm ▸ cert168
  · exact h.symm ▸ cert169

end E1020
