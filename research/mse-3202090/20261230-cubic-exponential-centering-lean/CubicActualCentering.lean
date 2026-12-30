
namespace CubicActualCentering

open Lean.Grind Std CubicActualSelectedMinor CubicSyntheticRoots CubicBinomialTriangularSpan
  CubicTriangularDeterminant CubicDeterminantListLaws CubicNumericActualDet

attribute [local instance] Lean.Grind.Semiring.natCast

variable {F : Type} [Field F]

def centeredEntry {K L R S : Nat} (hL : 0<L) (a1 a2 C : F)
    (m : Nat) (i : Fin (K*L)) (j : Fin R×Fin S) : F :=
  (((CubicDeterminantConstants.fac (decodeRow hL i).1.val:Nat):F)⁻¹*
    (((j.1.val*m+j.2.val:Nat):F)-C)^(decodeRow hL i).1.val)*
    (a1^j.1.val*a2^j.2.val)^(decodeRow hL i).2.val

theorem centered_minor_eq {K L R S : Nat} (hL : 0<L) (a1 a2 C : F) (m : Nat)
    (cols : Fin (K*L)→Fin R×Fin S) (h2 : (2:F)≠0)
    (hnat : Function.Injective fun a : Nat=>(a:F)) :
    numericDet (fun i j=>centeredEntry hL a1 a2 C m i (cols j)) (completeChoices F (K*L)) =
      numericDet (fun i j=>laurentEntry hL pascalChoose a1 a2 m i (cols j))
        (completeChoices F (K*L)) := by
  simp only [complete_numeric_det_eq]
  apply determinant_unit_triangular _ _ h2
  intro i
  let k := (decodeRow hL i).1.val
  let l := (decodeRow hL i).2
  let prev (t : Fin k) : Fin (K*L) :=
    encodeRow (⟨t.val,Nat.lt_trans t.isLt (decodeRow hL i).1.isLt⟩,l)
  have earlier (t : Fin k) : (prev t).val<i.val := by
    change t.val*L+l.val<i.val
    have h := Nat.mul_lt_mul_of_pos_right t.isLt hL
    have e : k*L+l.val=i.val := congrArg Fin.val (encode_decode hL i)
    omega
  obtain ⟨v,hv⟩ := centered_monomial_triangular C k hnat
  refine ⟨(List.finRange k).map (fun t=>(prev t,v t)),?_,?_⟩
  · intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact earlier z
  intro j
  let x := (cols j).1.val*m+(cols j).2.val
  let W := (a1^(cols j).1.val*a2^(cols j).2.val)^l.val
  have ev := hv (x:F)
  simp only [centered_monomial_evaluation,ev_binCombo,binPoly_nat_eval _ _ hnat] at ev
  have hs :
      sparseRowCombo (fun i j=>laurentEntry hL pascalChoose a1 a2 m i (cols j))
        ((List.finRange k).map (fun t=>(prev t,v t))) j =
        ((List.finRange k).map (fun t=>v t*(pascalChoose x t.val:F))).sum*W := by
    unfold sparseRowCombo
    rw [←CubicDeterminantListLaws.sum_map_mul_right,List.map_map]
    apply congrArg (fun p : List F=>p.sum)
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def,laurentEntry,prev,decode_encode]
    change v t*((pascalChoose x t.val:F)*W)=v t*(pascalChoose x t.val:F)*W
    exact (Semiring.mul_assoc _ _ _).symm
  rw [hs]
  change (((CubicDeterminantConstants.fac k:Nat):F)⁻¹*((x:F)-C)^k)*W =
    (pascalChoose x k:F)*W+
      ((List.finRange k).map (fun t=>v t*(pascalChoose x t.val:F))).sum*W
  rw [ev,Semiring.right_distrib]

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- The selected minor remains nonzero when each binomial is replaced by
    the shifted monomial of the same degree and leading coefficient. -/
theorem actual_centered_laurent_minor {K L : Nat} (hL : 0<L) (a1 a2 u s C : F)
    (m R S2 : Nat)
    (two : (2:F)≠0) (hnat : Function.Injective fun a : Nat=>(a:F))
    (h1 : a1≠0) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤m) (hcard : (K-1)*L<R*S2) :
    ∃ cols : Fin (K*L)→Fin R×Fin (S2+L-1), Function.Injective cols ∧
      numericDet (fun i j=>centeredEntry hL a1 a2 C m i (cols j))
      (completeChoices F (K*L))≠0 := by
  obtain ⟨cols,inj,ne⟩ := CubicActualRankAndCoefficients.actual_laurent_minor_complete
    hL a1 a2 u s m R S2 two hnat h1 hu hs ratio hms hcard
  exact ⟨cols,inj,by rwa [centered_minor_eq hL a1 a2 C m cols two hnat]⟩

#print axioms centered_minor_eq
#print axioms actual_centered_laurent_minor

end CubicActualCentering
