module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Piecewise
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.NormNum

namespace A023393LocalPrivateProbe

structure TickRow where
  a : ℕ
  b : ℕ
  k : ℕ

def TickRow.OK (e : TickRow) : Prop :=
  let d : ℕ := 1000000000000000
  let y : ℕ := e.k * 3141592654
  e.a ≤ e.b ∧ e.k ≤ 1000000 ∧
    360*d^6*(e.b-e.a)^2 + 360*d^4*y^2*(e.a*e.b) + y^6*(e.a*e.b) ≤
      360*d^6*4000000 + 30*d^2*y^4*(e.a*e.b)

instance (e : TickRow) : Decidable e.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def fstIdx (p : Nat) : Fin 8 := ⟨p/8%8,Nat.mod_lt _ (by decide)⟩
def sndIdx (p : Nat) : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩

theorem fst_value {p : Nat} (hp : p/8 < 8) : (fstIdx p).val=p/8 :=
  Nat.mod_eq_of_lt hp
theorem snd_value (p : Nat) : (sndIdx p).val=p%8 := rfl

private def checkedRows : Array TickRow :=
  #[⟨2586,2586,252766⟩,⟨2828,2828,230088⟩]

private def finiteCheck : Bool :=
  (List.range 2).all (fun i => decide ((checkedRows[i]?.getD ⟨0,0,0⟩).OK))

theorem validRowsProof : finiteCheck=true := by decide +kernel
theorem exactIndex : (sndIdx 137).val=1 := by decide +kernel

end A023393LocalPrivateProbe

#print axioms A023393LocalPrivateProbe.snd_value
#print axioms A023393LocalPrivateProbe.validRowsProof
#print axioms A023393LocalPrivateProbe.exactIndex
