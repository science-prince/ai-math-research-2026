import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert60 : Chain 60 2 :=
  @Chain.more 60 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 60 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 60 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 60 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 60 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 60 41 86 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 60 87 199 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 60 200 548 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 60 549 3173 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 60 3174 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert61 : Chain 61 2 :=
  @Chain.more 61 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 61 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 61 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 61 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 61 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 61 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 61 93 231 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 61 232 901 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 61 902 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert62 : Chain 62 2 :=
  @Chain.more 62 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 62 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 62 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 62 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 62 24 50 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 62 51 118 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 62 119 367 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 62 368 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert63 : Chain 63 2 :=
  @Chain.more 63 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 63 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 63 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 63 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 63 20 40 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 63 41 87 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 63 88 208 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 63 209 658 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 63 659 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert64 : Chain 64 2 :=
  @Chain.more 64 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 64 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 64 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 64 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 64 20 42 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 64 43 95 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 64 96 254 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 64 255 1296 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 64 1297 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert65 : Chain 65 2 :=
  @Chain.more 65 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 65 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 65 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 65 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 65 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 65 50 106 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 65 107 244 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 65 245 685 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 65 686 6744 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 65 6745 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert66 : Chain 66 2 :=
  @Chain.more 66 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 66 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 66 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 66 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 66 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 66 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 66 93 229 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 66 230 838 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 66 839 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert67 : Chain 67 2 :=
  @Chain.more 67 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 67 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 67 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 67 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 67 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 67 42 96 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 67 97 266 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 67 267 1737 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 67 1738 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert68 : Chain 68 2 :=
  @Chain.more 68 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 68 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 68 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 68 12 23 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 68 24 49 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 68 50 108 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 68 109 253 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 68 254 752 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.more 68 753 31707 (by decide) (by decide) (by unfold finiteCheck; decide)
                    (@Chain.last 68 31708 (by decide) (by unfold infiniteCheck; decide))))))))))

theorem cert69 : Chain 69 2 :=
  @Chain.more 69 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 69 3 4 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 69 5 9 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 69 10 19 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 69 20 41 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 69 42 92 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 69 93 231 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 69 232 834 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 69 835 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem chain60_69 (s : Nat) (ha : 60 ≤ s) (hb : s ≤ 69) : Chain s 2 := by
  rcases (show s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert60
  · exact h.symm ▸ cert61
  · exact h.symm ▸ cert62
  · exact h.symm ▸ cert63
  · exact h.symm ▸ cert64
  · exact h.symm ▸ cert65
  · exact h.symm ▸ cert66
  · exact h.symm ▸ cert67
  · exact h.symm ▸ cert68
  · exact h.symm ▸ cert69

end E1020
