import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert90 : Chain 90 2 :=
  @Chain.more 90 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 90 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 90 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 90 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 90 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 90 42 94 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 90 95 248 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 90 249 1237 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 90 1238 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert91 : Chain 91 2 :=
  @Chain.more 91 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 91 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 91 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 91 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 91 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 91 43 97 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 91 98 274 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 91 275 2149 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 91 2150 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert92 : Chain 92 2 :=
  @Chain.more 92 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 92 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 92 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 92 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 92 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 92 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 92 88 200 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 92 201 530 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 92 531 2527 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 92 2528 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert93 : Chain 93 2 :=
  @Chain.more 93 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 93 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 93 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 93 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 93 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 93 42 90 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 93 91 211 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 93 212 629 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 93 630 14223 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 93 14224 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert94 : Chain 94 2 :=
  @Chain.more 94 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 94 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 94 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 94 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 94 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 94 42 93 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 94 94 230 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 94 231 809 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 94 810 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert95 : Chain 95 2 :=
  @Chain.more 95 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 95 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 95 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 95 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 95 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 95 54 123 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 95 124 342 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 95 343 2676 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 95 2677 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert96 : Chain 96 2 :=
  @Chain.more 96 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 96 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 96 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 96 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 96 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 96 55 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 96 129 385 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 96 386 13723 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 96 13724 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert97 : Chain 97 2 :=
  @Chain.more 97 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 97 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 97 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 97 10 20 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 97 21 45 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 97 46 107 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 97 108 312 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 97 313 5311 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 97 5312 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert98 : Chain 98 2 :=
  @Chain.more 98 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 98 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 98 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 98 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 98 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 98 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 98 88 200 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 98 201 537 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 98 538 2883 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 98 2884 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert99 : Chain 99 2 :=
  @Chain.more 99 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 99 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 99 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 99 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 99 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 99 53 117 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 99 118 295 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 99 296 1065 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 99 1066 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain90_99 (s : Nat) (ha : 90 ≤ s) (hb : s ≤ 99) : Chain s 2 := by
  rcases (show s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert90
  · exact h.symm ▸ cert91
  · exact h.symm ▸ cert92
  · exact h.symm ▸ cert93
  · exact h.symm ▸ cert94
  · exact h.symm ▸ cert95
  · exact h.symm ▸ cert96
  · exact h.symm ▸ cert97
  · exact h.symm ▸ cert98
  · exact h.symm ▸ cert99

end E1020
