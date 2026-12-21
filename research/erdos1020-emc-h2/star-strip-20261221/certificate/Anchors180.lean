import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert180 : Chain 180 2 :=
  @Chain.more 180 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 180 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 180 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 180 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 180 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 180 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 180 119 295 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 180 296 1083 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 180 1084 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert181 : Chain 181 2 :=
  @Chain.more 181 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 181 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 181 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 181 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 181 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 181 53 119 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 181 120 304 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 181 305 1202 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 181 1203 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert182 : Chain 182 2 :=
  @Chain.more 182 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 182 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 182 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 182 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 182 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 182 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 182 93 226 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 182 227 746 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 182 747 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert183 : Chain 183 2 :=
  @Chain.more 183 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 183 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 183 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 183 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 183 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 183 53 119 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 183 120 311 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 183 312 1424 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 183 1425 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert184 : Chain 184 2 :=
  @Chain.more 184 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 184 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 184 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 184 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 184 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 184 54 123 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 184 124 329 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 184 330 1741 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 184 1742 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert185 : Chain 185 2 :=
  @Chain.more 185 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 185 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 185 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 185 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 185 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 185 42 93 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 185 94 237 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 185 238 908 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 185 909 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert186 : Chain 186 2 :=
  @Chain.more 186 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 186 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 186 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 186 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 186 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 186 54 123 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 186 124 338 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 186 339 2229 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 186 2230 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert187 : Chain 187 2 :=
  @Chain.more 187 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 187 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 187 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 187 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 187 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 187 54 125 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 187 126 356 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 187 357 3036 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 187 3037 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert188 : Chain 188 2 :=
  @Chain.more 188 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 188 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 188 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 188 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 188 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 188 43 96 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 188 97 253 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 188 254 1174 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 188 1175 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert189 : Chain 189 2 :=
  @Chain.more 189 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 189 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 189 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 189 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 189 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 189 54 126 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 189 127 369 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 189 370 4940 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 189 4941 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain180_189 (s : Nat) (ha : 180 ≤ s) (hb : s ≤ 189) : Chain s 2 := by
  rcases (show s = 180 ∨ s = 181 ∨ s = 182 ∨ s = 183 ∨ s = 184 ∨ s = 185 ∨ s = 186 ∨ s = 187 ∨ s = 188 ∨ s = 189 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert180
  · exact h.symm ▸ cert181
  · exact h.symm ▸ cert182
  · exact h.symm ▸ cert183
  · exact h.symm ▸ cert184
  · exact h.symm ▸ cert185
  · exact h.symm ▸ cert186
  · exact h.symm ▸ cert187
  · exact h.symm ▸ cert188
  · exact h.symm ▸ cert189

end E1020
