import WiderGlobalUnsignedRankGateV1

namespace WiderStrippedRawAPGateV3
open WiderGlobalUnsignedRankGateV1

/-- Only a short arithmetic progression is multiplied in any one checker call. -/
def rawProduct (r a lo width : ℕ) : ℕ :=
  ((List.range' lo width).map (fun j => a+r*j)).prod

def NoAP (Q r a lo hi : ℕ) : Prop :=
  ∀ j : ℕ, lo≤j → j<hi → 1<a+r*j → ¬ (a+r*j)∣Q

theorem fromRemainder {Q r a lo width inv : ℕ}
    (cert : Q*inv % rawProduct r a lo width=1) :
    NoAP Q r a lo (lo+width) := by
  intro j hj0 hj1 hj hD
  have hm : j∈List.range' lo width := List.mem_range'_1.mpr ⟨hj0,hj1⟩
  have hp : (a+r*j)∣rawProduct r a lo width :=
    dvdListProduct (List.mem_map.mpr ⟨j,hm,rfl⟩)
  have h1 : (a+r*j)∣Q*inv % rawProduct r a lo width :=
    (Nat.dvd_mod_iff hp).mpr (Nat.dvd_mul_right_of_dvd hD inv)
  rw [cert] at h1
  exact (not_le_of_gt hj) (Nat.le_of_dvd (by decide : 0<1) h1)

theorem joinAP {Q r a lo mid hi : ℕ}
    (hL : NoAP Q r a lo mid) (hR : NoAP Q r a mid hi) :
    NoAP Q r a lo hi := by
  intro j h0 h1 h2
  by_cases hj : j<mid
  · exact hL j h0 hj h2
  · exact hR j (Nat.le_of_not_gt hj) h1 h2

theorem pastBoundary {Q p r C : ℕ}
    (hr : 0<r) (hp : 1<p) (hd : p∣Q)
    (hForms : (∃ j : ℕ,p=1+r*j) ∨ (∃ j : ℕ,p=r-1+r*j))
    (hPlus : NoAP Q r 1 0 (C/r+1)) (hMinus : NoAP Q r (r-1) 0 (C/r+1)) :
    C≤p := by
  by_contra h
  have hlt : p<C := Nat.lt_of_not_ge h
  have ii {a j : ℕ} (hj : p=a+r*j) (hk : NoAP Q r a 0 (C/r+1)) : False := by
    have hM : j*r≤C := by rw [Nat.mul_comm]; omega
    have hs : j≤C/r := (Nat.le_div_iff_mul_le hr).mpr hM
    exact hk j (by omega) (by omega) (hj ▸ hp) (hj ▸ hd)
  rcases hForms with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ii hj hPlus
  · exact ii hj hMinus

theorem strippedDivisor {p F Q : ℕ} (hp : p.Prime) (hF : p∣F)
    (G : List (ℕ×ℕ)) (hG : ∀ z∈G,z.1.Prime ∧ p≠z.1)
    (hId : F=Q*(G.map (fun z => z.1^z.2)).prod) : p∣Q := by
  rw [hId] at hF
  exact (hp.dvd_mul.mp hF).resolve_right (avoidPowers hp G hG)

def Trial (p lo hi : ℕ) : Prop :=
  ∀ d : ℕ, lo≤d → d<hi → ¬d∣p

def trialCheck (p lo len : ℕ) : Bool :=
  (List.range' lo len).all (fun d => p % d != 0)

theorem trialSound {p lo len : ℕ} (h : trialCheck p lo len=true) :
    Trial p lo (lo+len) := by
  intro d h0 h1 hd
  have hm : d∈List.range' lo len := List.mem_range'_1.mpr ⟨h0,h1⟩
  have htest := (List.all_eq_true.mp h) d hm
  have hn : p%d=0 := Nat.mod_eq_zero_of_dvd hd
  simp only [hn,bne_self_eq_false,Bool.false_eq_true] at htest

theorem joinTrial {p lo mid hi : ℕ} (hL : Trial p lo mid) (hR : Trial p mid hi) :
    Trial p lo hi := by
  intro d h0 h1
  by_cases hj : d<mid
  · exact hL d h0 hj
  · exact hR d (Nat.le_of_not_gt hj) h1

theorem primeFromTrials {p C : ℕ} (hp : 2≤p) (hC : p<C*C) (h : Trial p 2 C) :
    p.Prime := by
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (by omega) hnp
  have hm := Nat.minFac_prime (show p≠1 by omega)
  have hlt : p.minFac<C := by
    by_contra hn
    have hh : C*C ≤ p.minFac*p.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_two] at hs
    omega
  exact h p.minFac hm.two_le hlt (Nat.minFac_dvd p)

#print axioms fromRemainder
#print axioms joinAP
#print axioms pastBoundary
#print axioms strippedDivisor
#print axioms trialSound
#print axioms joinTrial
#print axioms primeFromTrials
end WiderStrippedRawAPGateV3
