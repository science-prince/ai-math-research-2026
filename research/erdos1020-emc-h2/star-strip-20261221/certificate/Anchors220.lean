import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert220 : Chain 220 2 :=
  @Chain.more 220 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 220 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 220 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 220 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 220 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 220 55 132 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 220 133 419 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 220 420 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert221 : Chain 221 2 :=
  @Chain.more 221 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 221 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 221 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 221 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 221 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 221 55 131 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 221 132 417 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 221 418 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert222 : Chain 222 2 :=
  @Chain.more 222 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 222 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 222 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 222 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 222 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 222 55 132 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 222 133 430 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 222 431 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert223 : Chain 223 2 :=
  @Chain.more 223 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 223 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 223 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 223 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 223 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 223 50 106 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 223 107 240 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 223 241 615 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 223 616 2461 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 223 2462 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert224 : Chain 224 2 :=
  @Chain.more 224 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 224 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 224 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 224 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 224 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 224 50 107 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 224 108 245 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 224 246 639 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 224 640 2913 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 224 2914 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert225 : Chain 225 2 :=
  @Chain.more 225 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 225 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 225 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 225 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 225 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 225 42 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 225 90 201 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 225 202 510 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 225 511 1961 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 225 1962 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert226 : Chain 226 2 :=
  @Chain.more 226 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 226 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 226 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 226 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 226 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 226 50 108 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 226 109 251 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 226 252 689 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 226 690 4339 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 226 4340 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert227 : Chain 227 2 :=
  @Chain.more 227 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 227 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 227 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 227 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 227 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 227 50 107 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 227 108 251 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 227 252 700 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 227 701 5218 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 227 5219 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert228 : Chain 228 2 :=
  @Chain.more 228 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 228 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 228 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 228 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 228 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 228 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 228 91 207 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 228 208 553 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 228 554 2879 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 228 2880 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert229 : Chain 229 2 :=
  @Chain.more 229 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 229 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 229 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 229 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 229 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 229 51 110 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 229 111 261 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 229 262 777 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 229 778 14105 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 229 14106 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem chain220_229 (s : Nat) (ha : 220 ≤ s) (hb : s ≤ 229) : Chain s 2 := by
  rcases (show s = 220 ∨ s = 221 ∨ s = 222 ∨ s = 223 ∨ s = 224 ∨ s = 225 ∨ s = 226 ∨ s = 227 ∨ s = 228 ∨ s = 229 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert220
  · exact h.symm ▸ cert221
  · exact h.symm ▸ cert222
  · exact h.symm ▸ cert223
  · exact h.symm ▸ cert224
  · exact h.symm ▸ cert225
  · exact h.symm ▸ cert226
  · exact h.symm ▸ cert227
  · exact h.symm ▸ cert228
  · exact h.symm ▸ cert229

end E1020
