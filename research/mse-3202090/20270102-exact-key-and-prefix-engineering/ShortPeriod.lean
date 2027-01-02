import SevenFinePhases

namespace CubicShortPeriod
open CubicSyntheticPeriods CubicInitSharedPhase CubicInitCachedImage CubicForbiddenPeriod CubicForbiddenGroupBit CubicCompactTail

private theorem fastPow_nat (q l e : Nat) : fastPow q l e=q^e%l := by
  rw [fastPow_eq,dpow_eq]

/-- The candidate period is independently tested. Its being a divisor is enough for
soundness, even when the modulus is composite. -/
def checksWith (D q e h r : Nat) (c : CheckedMark) : Bool :=
  (decide (1 < c.ell ∧ 0 < h) && (fastPow q c.ell r == 1)) &&
    (List.range h).all (fun b => c.marks.test
      (subtractMod (fastPow q c.ell ((e+D*b)%r)) q c.ell))

theorem checksWith_sound (D q e h r : Nat) (c : CheckedMark) (divisor : r ∣ D*h)
    (ok : checksWith D q e h r c = true) : witnessCheck D q e 1 0 h c = true := by
  obtain ⟨ok1,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hh,period⟩ := Bool.and_eq_true_iff.mp ok1
  obtain ⟨hl,hh0⟩ : 1 < c.ell ∧ 0 < h := of_decide_eq_true hh
  have period' : q^r%c.ell=1 := by simpa only [fastPow_nat] using (beq_iff_eq.mp period)
  have long : dpow q c.ell (D*h) = 1 := by
    rw [dpow_eq,power_period q c.ell r _ hl period',Nat.mod_eq_zero_of_dvd divisor,Nat.pow_zero,Nat.mod_eq_of_lt hl]
  unfold witnessCheck
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl,hh0,Nat.one_dvd _⟩,
    beq_iff_eq.mpr long⟩, List.all_eq_true.mpr ?_⟩
  intro b hb
  have src := List.all_eq_true.mp all b (by simpa only [Nat.div_one] using hb)
  have eq : fastPow q c.ell ((e+D*b)%r)=dpow q c.ell (e+D*b) := by
    simpa only [fastPow_nat,dpow_eq] using (power_period q c.ell r (e+D*b) hl period').symm
  rw [eq] at src
  simpa only [Nat.one_mul,Nat.zero_add] using src

def fastCheck (D q e h : Nat) (c : CheckedMark) : Bool :=
  checksWith D q e h (Nat.gcd (D*h) (c.ell-1)) c || checksWith D q e h (D*h) c

theorem fastCheck_sound (D q e h : Nat) (c : CheckedMark)
    (ok : fastCheck D q e h c = true) : witnessCheck D q e 1 0 h c = true := by
  rcases Bool.or_eq_true_iff.mp ok with h1 | h2
  · exact checksWith_sound D q e h _ c (Nat.gcd_dvd_left _ _) h1
  · exact checksWith_sound D q e h _ c (Nat.dvd_refl _) h2

def tryMark (D q e h idx : Nat) (marks : Array CheckedMark) : Bool :=
  match marks[idx]? with
  | none => false
  | some c => fastCheck D q e h c

theorem tryMark_sound (D q e h idx : Nat) (marks : Array CheckedMark) (p m : Nat)
    (ok : tryMark D q e h idx marks=true) (hm : m%D=e) : p^3+q≠q^m+p := by
  cases v : marks[idx]? with
  | none => simp only [tryMark,v,Bool.false_eq_true] at ok
  | some c =>
    have good : fastCheck D q e h c = true := by simpa only [tryMark,v] using ok
    apply branch_sound D q e 1 0 p m marks (some ⟨idx,h⟩) hm (by decide) (Nat.mod_one _)
    simpa only [branchOK,v] using fastCheck_sound D q e h c good

#print axioms checksWith_sound
#print axioms tryMark_sound
end CubicShortPeriod
