import OfficialDyadicPrefix
import DyadicFrontStep

/-!
Exact dyadic left fronts for the official Booker–Alkan sequence.
The official dyadic-band result is used for the pre-existing right bounds.
-/
namespace A335898Dyadic

open OMA.S_oeis_a335898 BookerAlkan
open OMA.R_oeis_a335898_R1_H1_R1
open A335898DyadicFront A335898DyadicTags

theorem rec2 (i : Nat) :
    a (i+2)=a ((i+1)/a (i+1))+a (i/a i) := by
  cases i with
  | zero => decide
  | succ j => exact recurrence j

private theorem posA (i : Nat) (hi : 0 < i) : 0 < a i := (basic i).2.1 hi

def RightGood (k r : Nat) : Prop :=
  (∀ n, n ≤ r → a n ≤ 2^k) ∧ a (r+1)=2^k+1

private theorem right_unique {k r s : Nat} (hr : RightGood k r) (hs : RightGood k s) :
    r=s := by
  rcases hr with ⟨hru,hrj⟩
  rcases hs with ⟨hsu,hsj⟩
  have rle : r ≤ s := by
    by_contra! h
    have e := hru (s+1) (by omega)
    omega
  have sle : s ≤ r := by
    by_contra! h
    have e := hsu (r+1) (by omega)
    omega
  omega

private theorem right_bound {k r : Nat} (hk : 2 ≤ k) (h : RightGood k r) :
    3*2^(k*(k+1)/2) ≤ r := by
  obtain ⟨P,L,Q,_,_,_,_,_,_,_,jq,_,_,qge,_,qu,_⟩ := bands k hk
  have he : Q=r := right_unique ⟨qu,jq⟩ h
  simpa [he] using qge

set_option maxHeartbeats 1800000 in
private theorem right_step {k r : Nat} (hk : 2 ≤ k) (good : RightGood k r) :
    RightGood (k+1) ((2*2^k)*(r+1)) := by
  let v := 2^k
  have hv : 4 ≤ v := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  obtain ⟨P,L,Q,p0,pL,LQ,Qu,Qb,past,flat,jump,_,_,_,_,upper,_⟩ := bands k hk
  have er : Q=r := right_unique ⟨upper,jump⟩ good
  subst Q
  let U := (2*v)*(r+1)
  have vv : 2^(k+1)=2*v := by dsimp [v]; rw [pow_succ,Nat.mul_comm]
  have ext := extend (v := v) hv p0 pL LQ Qu Qb past flat
  have ml : L+1 ≤ r+1 := by omega
  have s := Nat.mul_le_mul_left (2*v) ml
  have natadd : (2*v)*(L+1)=2*v*L+2*v := by ring
  rw [natadd] at s
  change 2*v*L+2*v ≤ U at s
  have vG : 3 ≤ 2*v := by omega
  have hLmul : L ≤ 2*v*L := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 2*v by omega)
  have gap : 2*v*L+3 ≤ U :=
    (Nat.add_le_add_left vG (2*v*L)).trans s
  have g0 : 2*v*L+2 ≤ U-1 := by clear * - gap; omega
  have z0 : L ≤ U-1 := by clear * - hLmul g0; omega
  have ueq0 : U-1 ≤ 2*v*(r+1) := by change U-1 ≤ U; omega
  have ueq1 : U ≤ 2*v*(r+1) := le_rfl
  have a0 : a (U-1)=2*v := (ext (U-1) z0 ueq0).2.2 g0
  have a1 : a U=2*v := (ext U (by clear * - z0; omega) ueq1).2.2
    (by clear * - gap; omega)
  have Uformula : U = r*(2*v)+2*v := by dsimp [U]; ring
  have quo0 : (U-1)/(2*v)=r := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have heq : (r+1)*(2*v)=U := by dsimp [U]; rw [Nat.mul_comm]
      omega
  have quo1 : U/(2*v)=r+1 := by
    have heq : U=(r+1)*(2*v) := by dsimp [U]; rw [Nat.mul_comm]
    rw [heq]
    exact Nat.mul_div_cancel _ (by omega)
  have rightJump : a (U+1)=2*v+1 := by
    have h := rec2 (U-1)
    rw [show U-1+2=U+1 by omega,show U-1+1=U by omega,a1,a0,quo1,quo0,
      jump,flat r (by omega) le_rfl] at h
    change a (U+1)=2*(2^k)+1
    dsimp [v] at *
    omega
  constructor
  · intro n hn
    rw [vv]
    by_cases h : n ≤ r
    · have h2 := upper n h
      change a n ≤ v at h2
      omega
    · exact (ext n (by omega) hn).2.1
  · rw [vv]
    exact rightJump

def V (j : Nat) : Nat := 2^(j+3)

def Right : Nat → Nat
  | 0 => 232
  | j+1 => (2*V j)*(Right j+1)

def Left : Nat → Nat
  | 0 => 111
  | j+1 => (2*V j)*(Left j+1)+(if (j+3)%2=0 then 1 else 0)

private theorem V_succ (j : Nat) : V (j+1)=2*V j := by
  unfold V
  rw [show j+1+3=j+3+1 by omega,pow_succ,Nat.mul_comm]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1800000 in
private theorem right_seed : RightGood 2 28 := by
  constructor
  · intro n hn
    interval_cases n <;> decide +kernel
  · decide +kernel

private theorem right_good (j : Nat) : RightGood (j+3) (Right j) := by
  induction j with
  | zero =>
    have h := right_step (by decide : 2 ≤ 2) right_seed
    exact h
  | succ j ih =>
    have h := right_step (by omega : 2 ≤ j+3) ih
    simpa only [Right, V, show j+1+3=j+3+1 by omega] using h

private def LeftGood (j : Nat) : Prop :=
  (∀ n, Left j < n → V j ≤ a n) ∧
  a (Left j-2)=V j ∧ a (Left j-1)=V j-1 ∧
  a (Left j)=V j-1 ∧ a (Left j+1)=V j ∧
  4*V j+1 ≤ Left j ∧ 2*Left j+3 ≤ Right j

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
private theorem left_seed : LeftGood 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, by decide⟩
  intro n h
  change 111 < n at h
  change 8 ≤ a n
  by_cases hlarge : 128 ≤ n
  · exact (envelope 3 (by decide)).2 n hlarge
  · interval_cases n <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem left_good (j : Nat) : LeftGood j := by
  induction j with
  | zero => exact left_seed
  | succ j ih =>
    obtain ⟨lo,s0,s1,s2,_,margin1,margin2⟩ := ih
    have hv : 2 ≤ V j := by
      change (2 : Nat)^1 ≤ 2^(j+3)
      exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (by omega : 1 ≤ j+3)
    have right0 := right_good j
    have right1 := right_good (j+1)
    have rbound := right_bound (by omega : 2 ≤ j+1+3) right1
    have oldHi : ∀ n, n ≤ Right j → a n ≤ V j := right0.1
    have newHi : ∀ n, n ≤ (2*V j)*(Right j+1) → a n ≤ 2*V j := by
      intro n hn
      have g := right1.1 n hn
      change a n ≤ V (j+1) at g
      rwa [V_succ] at g
    have newTail : ∀ n, (2*V j)*(Right j+1) < n → 2*V j ≤ a n := by
      intro n hn
      have htr : 2*2^((j+1+3)*(j+1+3+1)/2) ≤ n := by
        change Right (j+1) < n at hn
        omega
      have h := (envelope (j+1+3) (by omega)).2 n htr
      change V (j+1) ≤ a n at h
      rwa [V_succ] at h
    have bit := binary_length_mod_three (j+3)
    change (4*V j)%3=(if (j+3)%2=0 then 1 else 2) at bit
    have erem : (4*V j)%3=1 ∨ (4*V j)%3=2 := by
      by_cases h : (j+3)%2=0 <;> simp [bit,h]
    have ebit : (if (4*V j)%3=1 then 1 else 0)=(if (j+3)%2=0 then 1 else 0) := by
      by_cases h : (j+3)%2=0 <;> simp [bit,h]
    have res := left_step a rec2 posA (V j) (Left j) (Right j)
      hv margin1 margin2 lo oldHi s0 s1 s2 newHi newTail erem
    dsimp only at res
    rw [ebit] at res
    simpa only [LeftGood, Left, Right, V_succ] using res

/-- Exact occurrence and exclusion; the left endpoint is the last strict low. -/
theorem exact_left_front (j : Nat) :
    a (Left j)=V j-1 ∧ ∀ n, Left j < n → V j ≤ a n :=
  ⟨(left_good j).2.2.2.1,(left_good j).1⟩

/-- The exact central plateau, with the two different neighboring values. -/
theorem principal_plateau (j : Nat) :
    (∀ n, Left j < n → n ≤ Right j → a n=V j) ∧
      a (Left j)=V j-1 ∧ a (Right j+1)=V j+1 := by
  refine ⟨?_,(exact_left_front j).1,(right_good j).2⟩
  intro n hL hR
  exact le_antisymm ((right_good j).1 n hR) ((left_good j).1 n hL)

#print axioms exact_left_front
#print axioms principal_plateau

end A335898Dyadic
