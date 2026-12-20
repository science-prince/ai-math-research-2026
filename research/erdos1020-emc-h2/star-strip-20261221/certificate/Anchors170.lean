import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert170 : Chain 170 2 :=
  @Chain.more 170 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 170 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 170 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 170 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 170 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 170 55 130 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 170 131 399 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 170 400 63166 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 170 63167 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert171 : Chain 171 2 :=
  @Chain.more 171 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 171 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 171 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 171 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 171 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 171 54 129 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 171 130 403 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 171 404 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert172 : Chain 172 2 :=
  @Chain.more 172 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 172 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 172 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 172 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 172 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 172 54 129 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 172 130 412 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 172 413 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert173 : Chain 173 2 :=
  @Chain.more 173 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 173 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 173 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 173 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 173 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 173 55 133 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 173 134 439 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 173 440 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert174 : Chain 174 2 :=
  @Chain.more 174 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 174 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 174 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 174 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 174 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 174 41 86 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 174 87 194 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 174 195 487 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 174 488 1791 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 174 1792 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert175 : Chain 175 2 :=
  @Chain.more 175 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 175 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 175 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 175 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 175 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 175 50 108 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 175 109 250 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 175 251 693 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 175 694 4590 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 175 4591 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert176 : Chain 176 2 :=
  @Chain.more 176 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 176 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 176 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 176 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 176 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 176 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 176 91 208 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 176 209 559 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 176 560 2995 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 176 2996 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert177 : Chain 177 2 :=
  @Chain.more 177 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 177 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 177 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 177 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 177 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 177 53 116 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 177 117 279 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 177 280 871 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 177 872 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert178 : Chain 178 2 :=
  @Chain.more 178 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 178 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 178 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 178 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 178 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 178 53 116 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 178 117 284 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 178 285 920 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 178 921 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert179 : Chain 179 2 :=
  @Chain.more 179 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 179 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 179 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 179 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 179 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 179 42 91 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 179 92 216 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 179 217 643 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 179 644 11561 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 179 11562 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem chain170_179 (s : Nat) (ha : 170 ≤ s) (hb : s ≤ 179) : Chain s 2 := by
  rcases (show s = 170 ∨ s = 171 ∨ s = 172 ∨ s = 173 ∨ s = 174 ∨ s = 175 ∨ s = 176 ∨ s = 177 ∨ s = 178 ∨ s = 179 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert170
  · exact h.symm ▸ cert171
  · exact h.symm ▸ cert172
  · exact h.symm ▸ cert173
  · exact h.symm ▸ cert174
  · exact h.symm ▸ cert175
  · exact h.symm ▸ cert176
  · exact h.symm ▸ cert177
  · exact h.symm ▸ cert178
  · exact h.symm ▸ cert179

end E1020
