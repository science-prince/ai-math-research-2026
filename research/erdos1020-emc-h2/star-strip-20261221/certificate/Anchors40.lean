import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert40 : Chain 40 2 :=
  @Chain.more 40 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 40 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 40 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 40 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 40 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 40 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 40 88 202 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 40 203 572 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 40 573 7442 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 40 7443 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert41 : Chain 41 2 :=
  @Chain.more 41 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 41 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 41 5 8 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 41 9 17 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 41 18 37 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 41 38 84 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 41 85 233 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 41 234 2082 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 41 2083 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert42 : Chain 42 2 :=
  @Chain.more 42 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 42 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 42 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 42 10 20 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 42 21 44 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 42 45 107 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 42 108 319 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 42 320 25657 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 42 25658 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert43 : Chain 43 2 :=
  @Chain.more 43 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 43 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 43 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 43 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 43 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 43 42 93 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 43 94 263 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 43 264 1887 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 43 1888 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert44 : Chain 44 2 :=
  @Chain.more 44 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 44 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 44 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 44 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 44 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 44 50 112 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 44 113 314 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 44 315 2550 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 44 2551 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert45 : Chain 45 2 :=
  @Chain.more 45 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 45 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 45 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 45 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 45 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 45 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 45 93 232 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 45 233 869 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 45 870 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert46 : Chain 46 2 :=
  @Chain.more 46 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 46 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 46 5 8 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 46 9 17 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 46 18 35 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 46 36 74 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 46 75 170 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 46 171 481 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 46 482 4032 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 46 4033 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert47 : Chain 47 2 :=
  @Chain.more 47 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 47 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 47 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 47 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 47 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 47 54 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 47 129 430 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 47 431 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert48 : Chain 48 2 :=
  @Chain.more 48 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 48 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 48 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 48 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 48 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 48 41 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 48 90 231 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 48 232 989 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 48 990 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert49 : Chain 49 2 :=
  @Chain.more 49 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 49 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 49 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 49 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 49 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 49 41 89 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 49 90 211 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 49 212 667 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 49 668 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain40_49 (s : Nat) (ha : 40 ≤ s) (hb : s ≤ 49) : Chain s 2 := by
  rcases (show s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert40
  · exact h.symm ▸ cert41
  · exact h.symm ▸ cert42
  · exact h.symm ▸ cert43
  · exact h.symm ▸ cert44
  · exact h.symm ▸ cert45
  · exact h.symm ▸ cert46
  · exact h.symm ▸ cert47
  · exact h.symm ▸ cert48
  · exact h.symm ▸ cert49

end E1020
