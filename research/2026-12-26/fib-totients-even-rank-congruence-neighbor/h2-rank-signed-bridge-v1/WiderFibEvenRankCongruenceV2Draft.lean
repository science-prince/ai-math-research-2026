import WiderFibEvenRankScalarV2Draft

namespace WiderFibEvenRankCongruenceV2Draft

open WiderFibEvenRankScalarV2Draft

private theorem oneNotMinusOne {p : ℕ} (hp5 : 5 < p) :
    (1:ZMod p)≠ -1 := by
  intro hh
  have hz : (2:ZMod p)=0 := by
    calc
      (2:ZMod p) = 1+1 := (one_add_one_eq_two).symm
      _ = (-1)+1 := congrArg (fun z : ZMod p => z+1) hh
      _ = 0 := neg_add_cancel 1
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

-- The two input facts about p-1 are the positive Frobenius neighbor data.
theorem splitShape {p k : ℕ} (hp : p.Prime) (hp5 : 5<p)
    (hwhole : p∣Nat.fib (2*k)) (hhalf : ¬p∣Nat.fib k)
    (hdiv : 2*k ∣ p-1) (hvalue : (Nat.fib p:ZMod p)=1) :
    (k%2=1 → ∃ j, p=1+(2*k)*j) ∧
    (k%2=0 → ∃ j, p=1+(4*k)*j) := by
  obtain ⟨q,hq⟩ := hdiv
  have hh := evenAtMultiple hp hwhole hhalf q
  rw [←hq,show p-1+1=p by omega,hvalue] at hh
  constructor
  · intro _
    exact ⟨q,by omega⟩
  · intro hk
    have hk1 : k%2 ≠ 1 := by omega
    have he : q%2=0 := by
      by_contra h
      rw [if_neg hk1,if_neg h] at hh
      exact oneNotMinusOne hp5 hh
    have hm : p-1=(4*k)*(q/2) := by
      calc
        p-1=(2*k)*q := hq
        _=(2*k)*(2*(q/2)) := congrArg (fun j : ℕ => (2*k)*j) (by omega)
        _=(4*k)*(q/2) := by ring
    exact ⟨q/2,by omega⟩

-- The two input facts about p+1 are the negative Frobenius neighbor data.
theorem nonsplitShape {p k : ℕ} (hp : p.Prime) (hp5 : 5<p)
    (hk : 0<k) (hwhole : p∣Nat.fib (2*k)) (hhalf : ¬p∣Nat.fib k)
    (hdiv : 2*k ∣ p+1) (hvalue : (Nat.fib (p+2):ZMod p)= -1) :
    k%2=0 ∧ ∃ j, p=2*k-1+(4*k)*j := by
  obtain ⟨q,hq⟩ := hdiv
  have hh := evenAtMultiple hp hwhole hhalf q
  rw [←hq,show p+1+1=p+2 by omega,hvalue] at hh
  have hke : k%2=0 := by
    by_contra h
    have h' : k%2=1 := by omega
    rw [if_pos h'] at hh
    exact oneNotMinusOne hp5 hh.symm
  have hqe : q%2=1 := by
    by_contra h
    have h' : q%2=0 := by omega
    have h'' : k%2≠1 := by omega
    rw [if_neg h'',if_pos h'] at hh
    exact oneNotMinusOne hp5 hh.symm
  have hm : p+1=2*k+(4*k)*(q/2) := by
    calc
      p+1=(2*k)*q := hq
      _=(2*k)*(2*(q/2)+1) := congrArg (fun j : ℕ => (2*k)*j) (by omega)
      _=2*k+(4*k)*(q/2) := by ring
  exact ⟨hke,q/2,by omega⟩

#print axioms splitShape
#print axioms nonsplitShape
end WiderFibEvenRankCongruenceV2Draft
