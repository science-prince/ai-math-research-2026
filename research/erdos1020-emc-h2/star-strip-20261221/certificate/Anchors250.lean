import RatioCore

namespace E1020
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem cert250 : Chain 250 2 :=
  @Chain.more 250 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 250 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 250 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 250 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 250 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 250 54 126 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 250 127 368 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 250 369 4652 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 250 4653 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert251 : Chain 251 2 :=
  @Chain.more 251 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 251 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 251 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 251 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 251 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 251 54 126 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 251 127 370 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 251 371 5439 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 251 5440 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert252 : Chain 252 2 :=
  @Chain.more 252 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 252 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 252 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 252 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 252 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 252 55 130 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 252 131 392 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 252 393 11734 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 252 11735 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert253 : Chain 253 2 :=
  @Chain.more 253 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 253 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 253 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 253 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 253 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 253 55 129 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 253 130 390 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 253 391 14331 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 253 14332 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert254 : Chain 254 2 :=
  @Chain.more 254 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 254 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 254 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 254 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 254 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 254 54 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 254 129 389 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 254 390 21475 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 254 21476 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert255 : Chain 255 2 :=
  @Chain.more 255 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 255 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 255 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 255 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 255 25 53 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 255 54 128 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 255 129 392 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.more 255 393 46463 (by decide) (by decide) (by unfold finiteCheck; decide)
                  (@Chain.last 255 46464 (by decide) (by unfold infiniteCheck; decide)))))))))

theorem cert256 : Chain 256 2 :=
  @Chain.more 256 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 256 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 256 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 256 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 256 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 256 55 131 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 256 132 411 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 256 412 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert257 : Chain 257 2 :=
  @Chain.more 257 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 257 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 257 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 257 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 257 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 257 55 131 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 257 132 413 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 257 414 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert258 : Chain 258 2 :=
  @Chain.more 258 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 258 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 258 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 258 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 258 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 258 55 132 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 258 133 424 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 258 425 (by decide) (by unfold infiniteCheck; decide))))))))

theorem cert259 : Chain 259 2 :=
  @Chain.more 259 2 2 (by decide) (by decide) (by unfold finiteCheck; decide)
    (@Chain.more 259 3 5 (by decide) (by decide) (by unfold finiteCheck; decide)
      (@Chain.more 259 6 11 (by decide) (by decide) (by unfold finiteCheck; decide)
        (@Chain.more 259 12 24 (by decide) (by decide) (by unfold finiteCheck; decide)
          (@Chain.more 259 25 54 (by decide) (by decide) (by unfold finiteCheck; decide)
            (@Chain.more 259 55 132 (by decide) (by decide) (by unfold finiteCheck; decide)
              (@Chain.more 259 133 429 (by decide) (by decide) (by unfold finiteCheck; decide)
                (@Chain.last 259 430 (by decide) (by unfold infiniteCheck; decide))))))))

theorem chain250_259 (s : Nat) (ha : 250 ≤ s) (hb : s ≤ 259) : Chain s 2 := by
  rcases (show s = 250 ∨ s = 251 ∨ s = 252 ∨ s = 253 ∨ s = 254 ∨ s = 255 ∨ s = 256 ∨ s = 257 ∨ s = 258 ∨ s = 259 by omega) with h | h | h | h | h | h | h | h | h | h
  · exact h.symm ▸ cert250
  · exact h.symm ▸ cert251
  · exact h.symm ▸ cert252
  · exact h.symm ▸ cert253
  · exact h.symm ▸ cert254
  · exact h.symm ▸ cert255
  · exact h.symm ▸ cert256
  · exact h.symm ▸ cert257
  · exact h.symm ▸ cert258
  · exact h.symm ▸ cert259

end E1020
