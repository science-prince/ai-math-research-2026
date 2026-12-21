import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert200 : Chain 200 2 :=
  @Chain.more 200 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 200 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 200 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 200 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 200 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 200 53 115 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 200 116 278 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 200 279 859 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 200 860 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert201 : Chain 201 2 :=
  @Chain.more 201 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 201 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 201 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 201 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 201 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 201 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 201 91 212 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 201 213 601 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 201 602 5146 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 201 5147 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert202 : Chain 202 2 :=
  @Chain.more 202 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 202 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 202 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 202 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 202 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 202 53 117 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 202 118 290 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 202 291 983 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 202 984 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert203 : Chain 203 2 :=
  @Chain.more 203 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 203 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 203 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 203 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 203 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 203 53 117 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 203 118 292 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 203 293 1043 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 203 1044 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert204 : Chain 204 2 :=
  @Chain.more 204 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 204 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 204 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 204 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 204 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 204 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 204 119 298 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 204 299 1120 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 204 1121 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert205 : Chain 205 2 :=
  @Chain.more 205 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 205 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 205 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 205 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 205 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 205 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 205 119 302 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 205 303 1181 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 205 1182 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert206 : Chain 206 2 :=
  @Chain.more 206 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 206 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 206 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 206 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 206 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 206 53 119 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 206 120 306 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 206 307 1283 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 206 1284 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert207 : Chain 207 2 :=
  @Chain.more 207 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 207 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 207 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 207 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 207 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 207 53 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 207 119 307 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 207 308 1330 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 207 1331 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert208 : Chain 208 2 :=
  @Chain.more 208 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 208 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 208 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 208 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 208 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 208 54 122 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 208 123 325 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 208 326 1606 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 208 1607 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert209 : Chain 209 2 :=
  @Chain.more 209 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 209 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 209 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 209 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 209 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 209 54 122 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 209 123 326 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 209 327 1700 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 209 1701 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain200_209 (s : Nat) (ha : 200 ≤ s) (hb : s ≤ 209) : Chain s 2 := by
  rcases (show s = 200 ∨ s = 201 ∨ s = 202 ∨ s = 203 ∨ s = 204 ∨ s = 205 ∨ s = 206 ∨ s = 207 ∨ s = 208 ∨ s = 209 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert200
  · exact h.symm ▸ cert201
  · exact h.symm ▸ cert202
  · exact h.symm ▸ cert203
  · exact h.symm ▸ cert204
  · exact h.symm ▸ cert205
  · exact h.symm ▸ cert206
  · exact h.symm ▸ cert207
  · exact h.symm ▸ cert208
  · exact h.symm ▸ cert209

end E1020
