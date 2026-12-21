import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert100 : Chain 100 2 :=
  @Chain.more 100 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 100 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 100 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 100 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 100 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 100 42 91 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 100 92 223 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 100 224 756 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 100 757 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert101 : Chain 101 2 :=
  @Chain.more 101 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 101 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 101 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 101 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 101 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 101 53 122 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 101 123 340 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 101 341 2356 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 101 2357 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert102 : Chain 102 2 :=
  @Chain.more 102 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 102 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 102 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 102 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 102 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 102 54 127 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 102 128 373 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 102 374 5922 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 102 5923 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert103 : Chain 103 2 :=
  @Chain.more 103 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 103 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 103 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 103 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 103 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 103 43 97 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 103 98 273 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 103 274 1977 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 103 1978 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert104 : Chain 104 2 :=
  @Chain.more 104 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 104 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 104 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 104 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 104 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 104 41 86 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 104 87 192 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 104 193 481 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 104 482 1835 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 104 1836 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert105 : Chain 105 2 :=
  @Chain.more 105 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 105 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 105 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 105 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 105 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 105 53 115 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 105 116 278 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 105 279 885 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 105 886 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert106 : Chain 106 2 :=
  @Chain.more 106 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 106 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 106 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 106 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 106 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 106 41 88 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 106 89 209 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 106 210 639 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 106 640 33177 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 106 33178 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert107 : Chain 107 2 :=
  @Chain.more 107 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 107 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 107 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 107 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 107 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 107 54 122 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 107 123 321 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 107 322 1517 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 107 1518 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert108 : Chain 108 2 :=
  @Chain.more 108 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 108 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 108 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 108 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 108 25 52 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 108 53 120 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 108 121 332 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 108 333 2127 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 108 2128 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert109 : Chain 109 2 :=
  @Chain.more 109 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 109 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 109 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 109 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 109 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 109 43 96 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 109 97 256 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 109 257 1263 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 109 1264 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain100_109 (s : Nat) (ha : 100 ≤ s) (hb : s ≤ 109) : Chain s 2 := by
  rcases (show s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 ∨ s = 105 ∨ s = 106 ∨ s = 107 ∨ s = 108 ∨ s = 109 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert100
  · exact h.symm ▸ cert101
  · exact h.symm ▸ cert102
  · exact h.symm ▸ cert103
  · exact h.symm ▸ cert104
  · exact h.symm ▸ cert105
  · exact h.symm ▸ cert106
  · exact h.symm ▸ cert107
  · exact h.symm ▸ cert108
  · exact h.symm ▸ cert109

end E1020
