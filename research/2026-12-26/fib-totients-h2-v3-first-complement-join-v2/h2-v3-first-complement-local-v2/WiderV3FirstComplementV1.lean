import WiderH2Segment13365
import WiderH2Segment13877ModularV25
import WiderH2Segment14389ModularV27
import WiderH2Segment14901
import WiderH2Segment15413
import WiderH2Segment15925
import WiderH2Segment16437
import WiderH2Segment16949V32Part1
import WiderH2Segment17173V32Part2
import WiderH2Segment17205V32Part3
import WiderH2Segment17461
import WiderH2Segment17973V34Mixed
import WiderH2Segment18485
import WiderH2Segment18997

namespace WiderV3FirstComplementV1

-- Verbatim first complement of the exact V3 UNVERIFIED reduction candidate.
-- This bridge proves the comparison without using any of the inherited premises.
def H2 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  let smallTotient2000001 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 2000001), (1 - (p : ℚ)⁻¹)
  let sizeCompatible2000001 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 2000001)).card
    (2000001 : ℚ) * smallTotient2000001 b ^ d ≤ (2000001 + (d : ℚ) * t) * smallTotient2000001 (Nat.fib u) ^ d
  ∀ n : ℕ, 13364 < n → n ≤ 19412 →
    sizeCompatible99989 n (n + 1) → sizeCompatible99989 (n + 1) n →
    sizeCompatible2000001 n (n + 1) → sizeCompatible2000001 (n + 1) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem unconditional : ∀ n : ℕ, 13364 < n → n ≤ 19412 →
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
  intro n hn hu
  by_cases h0 : n ≤ 13876
  · exact WiderH2Segment13365.covered n (by omega) h0
  ·
    by_cases h1 : n ≤ 14388
    · exact WiderH2Segment13877ModularV25.covered n (by omega) h1
    ·
      by_cases h2 : n ≤ 14900
      · exact WiderH2Segment14389ModularV27.covered n (by omega) h2
      ·
        by_cases h3 : n ≤ 15412
        · exact WiderH2Segment14901.covered n (by omega) h3
        ·
          by_cases h4 : n ≤ 15924
          · exact WiderH2Segment15413.covered n (by omega) h4
          ·
            by_cases h5 : n ≤ 16436
            · exact WiderH2Segment15925.covered n (by omega) h5
            ·
              by_cases h6 : n ≤ 16948
              · exact WiderH2Segment16437.covered n (by omega) h6
              ·
                by_cases h7 : n ≤ 17172
                · exact WiderH2Segment16949V32Part1.covered n (by omega) h7
                ·
                  by_cases h8 : n ≤ 17204
                  · exact WiderH2Segment17173V32Part2.covered n (by omega) h8
                  ·
                    by_cases h9 : n ≤ 17460
                    · exact WiderH2Segment17205V32Part3.covered n (by omega) h9
                    ·
                      by_cases h10 : n ≤ 17972
                      · exact WiderH2Segment17461.covered n (by omega) h10
                      ·
                        by_cases h11 : n ≤ 18484
                        · exact WiderH2Segment17973V34Mixed.covered n (by omega) h11
                        ·
                          by_cases h12 : n ≤ 18996
                          · exact WiderH2Segment18485.covered n (by omega) h12
                          ·
                            exact WiderH2Segment18997.covered n (by omega) (by omega)

theorem firstComplement : H2 := by
  dsimp only [H2]
  intro n hn hu _ _ _ _
  exact unconditional n hn hu

#print axioms unconditional
#print axioms firstComplement

end WiderV3FirstComplementV1
