
namespace CubicActualRankAndCoefficients

open Lean.Grind Std CubicDeterminantElimination CubicDeterminantListLaws CubicNumericActualDet
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Field F]

theorem complete_numeric_det_zero_left_null (d : Nat) (M : Fin d→Fin d→F)
    (two : (2:F)≠0)
    (h : CubicSyntheticRoots.numericDet M (completeChoices F d)=0) :
    ∃ v : Fin d→F, (∃ j,v j≠0) ∧
      ∀ j,((List.finRange d).map (fun i=>v i*M i j)).sum=0 := by
  rw [complete_numeric_det_eq] at h
  exact determinant_zero_has_left_null M two h

theorem actual_bivariate_complete_determinant_zero {n : Nat}
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : Fin n→F) (D C : Nat)
    (two : (2:F)≠0)
    (low : 160000*D+82400*n*C+80000*n<70591*n^2) :
    CubicBivariateTaylor.finiteBivarCoefficient
      (fun M=>CubicSyntheticRoots.numericDet M (completeChoices F n)) m a b k z r D C=0 := by
  apply CubicBivariateTaylor.finiteBivarCoefficient_zero _ _ _ _ _ _ _ _ _ low
  · intro M i j ne e
    exact complete_numeric_det_equal_rows M i j ne two e
  · intro M v hv
    exact complete_numeric_det_row_scaled_zero v M hv

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- The literal Laurent/binomial array has a nonzero square minor for
    the actual finite signed list. There are no abstract determinant-law
    arguments. The ordered-real and grid/size bounds are still hypotheses. -/
theorem actual_laurent_minor_complete {K L : Nat} (hL : 0<L) (a1 a2 u s : F)
    (m R S2 : Nat)
    (two : (2:F)≠0) (hnat : Function.Injective fun a : Nat=>(a:F))
    (h1 : a1≠0) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤m) (hcard : (K-1)*L<R*S2) :
    ∃ cols : Fin (K*L)→Fin R×Fin (S2+L-1), Function.Injective cols ∧
      CubicSyntheticRoots.numericDet
        (fun i j=>CubicActualSelectedMinor.laurentEntry hL CubicSyntheticRoots.pascalChoose a1 a2 m i (cols j))
        (completeChoices F (K*L))≠0 := by
  exact CubicActualSelectedMinor.actual_laurent_minor hL CubicSyntheticRoots.pascalChoose
    (fun n=>by simp [CubicSyntheticRoots.pascalChoose])
    (fun _=>rfl) (fun _ _=>rfl)
    a1 a2 u s m R S2 (completeChoices F) hnat h1 hu hs ratio hms hcard
    (fun d M h=>complete_numeric_det_zero_left_null d M two h)
    (fun _ M v hn kn=>complete_numeric_det_right_null M v two hn kn)

#print axioms complete_numeric_det_zero_left_null
#print axioms actual_bivariate_complete_determinant_zero
#print axioms actual_laurent_minor_complete

end CubicActualRankAndCoefficients
