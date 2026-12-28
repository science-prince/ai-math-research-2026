import Lean.Elab.Tactic.Omega

namespace CubicResidue

def accepts (l e a : Nat) : Bool :=
  (List.range l).any fun z => (z^3+a)%l == (a^e+z)%l

def count (l e : Nat) : Nat :=
  ((List.range l).filter fun a => a != 0 && accepts l e a).length

theorem pow_period_mod (q l D m : Nat) (h : q^D%l = 1%l) :
    q^m%l = q^(m%D)%l := by
  have hb : q^(D*(m/D))%l=1%l := by
    rw [Nat.pow_mul, Nat.pow_mod, h]
    exact (Nat.pow_mod 1 (m/D) l).symm.trans (by rw [Nat.one_pow])
  calc
    q^m%l = (q^(m%D)*q^(D*(m/D)))%l := by
      rw [← Nat.pow_add, Nat.mod_add_div]
    _ = (q^(m%D)%l*(1%l))%l := by rw [Nat.mul_mod, hb]
    _ = q^(m%D)%l := by rw [← Nat.mul_mod, Nat.mul_one]

theorem admits_reduced (p q l D m : Nat) (hl : 0<l) (h : q^D%l=1%l)
    (he : p^3+q=q^m+p) : accepts l (m%D) (q%l)=true := by
  unfold accepts
  apply List.any_eq_true.mpr
  refine ⟨p%l,List.mem_range.mpr (Nat.mod_lt p hl),?_⟩
  apply beq_iff_eq.mpr
  calc
    ((p%l)^3+q%l)%l = (p^3+q)%l := by
      rw [Nat.add_mod (p^3), Nat.pow_mod]
      rw [Nat.add_mod ((p%l)^3), Nat.mod_mod]
    _ = (q^m+p)%l := congrArg (· % l) he
    _ = ((q%l)^(m%D)+p%l)%l := by
      rw [Nat.add_mod (q^m), pow_period_mod q l D m h, Nat.pow_mod]
      rw [Nat.add_mod ((q%l)^(m%D)), Nat.mod_mod]

theorem tables_small :
    (List.range 2).map (fun a => count 5 (2*a)) = [2,2] ∧
    (List.range 3).map (fun a => count 7 (2*a)) = [4,3,5] ∧
    (List.range 8).map (fun a => count 17 (2*a)) = [10,8,10,6,10,8,10,6] := by decide

#print axioms pow_period_mod
#print axioms admits_reduced
#print axioms tables_small

end CubicResidue

namespace CubicPlusOne
open CubicResidue

def noRoot (l : Nat) : Bool :=
  !((List.range l).any (fun z => z^3%l == (z+2)%l))

theorem qMinusOne (q l : Nat) (l2 : 2≤l) (hd : l∣q+1) :
    q%l=l-1 := by
  have hp : 0<l := by omega
  have h := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1<l by omega)] at h
  have bl := Nat.mod_lt q hp
  by_cases u : q%l+1<l
  · rw [Nat.mod_eq_of_lt u] at h
    omega
  · omega

theorem qSquare (q l : Nat) (l2 : 2≤l) (hq : q%l=l-1) :
    q^2%l=1%l := by
  calc
    q^2%l = ((q%l)^2)%l := Nat.pow_mod q 2 l
    _ = ((l-2)*l+1)%l := by
      rw [hq,show l-1=l-2+1 by omega]
      have h : (l-2+1)^2=(l-2)*(l-2+2)+1 := by grind
      rw [show l-2+2=l by omega] at h
      rw [h]
    _ = 1%l := by rw [Nat.add_mod,Nat.mul_mod]; simp

theorem hasRoot (p q s l : Nat) (l2 : 2≤l) (hd : l∣q+1)
    (eq : p^3+q=q^(2*s)+p) :
    ∃ z<l, z^3%l=(z+2)%l := by
  have hq := qMinusOne q l l2 hd
  have h2 := qSquare q l l2 hq
  have h := admits_reduced p q l 2 (2*s) (by omega) h2 eq
  rw [show (2*s)%2=0 by omega,hq] at h
  unfold accepts at h
  obtain ⟨z,hz,h⟩ := List.any_eq_true.mp h
  have H := List.mem_range.mp hz
  have H0 : (z^3+(l-1))%l=(1+z)%l := by
    simpa only [Nat.pow_zero] using beq_iff_eq.mp h
  have hcong : ((z^3+(l-1))+1)%l=((1+z)+1)%l := by
    rw [Nat.add_mod (z^3+(l-1)),Nat.add_mod (1+z),H0]
  have e : (z^3+(l-1))+1=z^3+l := by omega
  have f : (1+z)+1=z+2 := by omega
  rw [e,f,Nat.add_mod_right] at hcong
  exact ⟨z,H,hcong⟩

theorem noForbiddenDivisor (p q s l : Nat) (l2 : 2≤l) (hbad : noRoot l=true)
    (eq : p^3+q=q^(2*s)+p) : ¬ l∣q+1 := by
  intro hd
  obtain ⟨z,hz,h⟩ := hasRoot p q s l l2 hd eq
  have hb : (List.range l).any (fun z => z^3%l == (z+2)%l)=true :=
    List.any_eq_true.mpr ⟨z,List.mem_range.mpr hz,beq_iff_eq.mpr h⟩
  simp [noRoot,hb] at hbad

theorem initialBad : [3,5,7,17,37,43,47,71,109,131,139,151,179].all noRoot=true := by
  decide +kernel

theorem initialPrimeObstructions (p q s l : Nat) (hl : 2≤l)
    (h : l∈[3,5,7,17,37,43,47,71,109,131,139,151,179])
    (eq : p^3+q=q^(2*s)+p) : ¬ l∣q+1 :=
  noForbiddenDivisor p q s l hl (List.all_eq_true.mp initialBad l h) eq

#print axioms hasRoot
#print axioms noForbiddenDivisor
#print axioms initialBad
#print axioms initialPrimeObstructions

end CubicPlusOne
