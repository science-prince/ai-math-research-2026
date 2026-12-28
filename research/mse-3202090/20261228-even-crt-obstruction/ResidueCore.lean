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
