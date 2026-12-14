import Part00
import Part01
import Part02
import Part03
import Part04
import Part05
import Part06
import Part07
import Part08
import Part09
import Part10
import Nine
import Prime619
open F22 R19
namespace VerifiedTen
set_option exponentiation.threshold 3500
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
theorem all3406 : span 0 3407 := (combine (combine (combine range0 range1) (combine range2 (combine range3 range4))) (combine (combine range5 (combine range6 range7)) (combine range8 (combine range9 range10))))
theorem knownPrime {k : Nat} (h : known k) : Pr (M k) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime3
  · exact prime7
  · exact prime11
  · exact prime13
  · exact prime47
  · exact prime127
  · exact prime149
  · exact prime181
  · exact Checked619.prime619
  · exact prime929
theorem exact3406 (k : Nat) (h : k<3407) : Pr ((5^k-1)/4) ↔ known k :=
  ⟨all3406 k (Nat.zero_le _) h, knownPrime⟩
theorem divisors3406 (k : Nat) (h : k<3407) :
    let n := (5^k-1)/4
    (1<n ∧ ∀ d : Nat, d ∣ n → d=1 ∨ d=n) ↔
    k=3 ∨ k=7 ∨ k=11 ∨ k=13 ∨ k=47 ∨ k=127 ∨ k=149 ∨ k=181 ∨ k=619 ∨ k=929 := by
  change (1<M k ∧ ∀ d : Nat, d ∣ M k → d=1 ∨ d=M k) ↔ known k
  rw [← exact3406 k h]
  constructor
  · rintro ⟨hn,hd⟩
    exact irr hn (fun d lt dv => (hd d dv).resolve_left (Nat.ne_of_gt lt))
  · intro hp
    have hn := hp.1
    refine ⟨hn,?_⟩
    intro d dv
    by_cases one : d=1
    · exact Or.inl one
    have pos : 0 < d := Nat.pos_of_dvd_of_pos dv (Nat.lt_trans Nat.zero_lt_one hp.1)
    exact Or.inr (primeDivisor hp dv (by omega))
#print axioms exact3406
#print axioms divisors3406
end VerifiedTen
