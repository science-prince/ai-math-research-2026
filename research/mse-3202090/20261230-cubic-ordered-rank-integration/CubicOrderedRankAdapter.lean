
namespace CubicOrderedRankAdapter

open Lean.Grind Std

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]
attribute [local instance] Semiring.natCast

/-- The actual rank-stage input from the ordered-real ratio and the full
    second rectangle, without any assumed injectivity of the alpha2 powers
    or distinctness/count hypotheses on a supplied list of grid points. -/
theorem full_rectangle_laurent_binomial_rows {K L : Nat}
    (choose : Nat→Nat→Nat) (coef : Fin K → Fin L → F)
    (choose0 : ∀ n,choose n 0=1) (chooseEmpty : ∀ k,choose 0 (k+1)=0)
    (chooseStep : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1))
    (a1 a2 u s : F) (m R S2 : Nat)
    (choices : (d : Nat) → List (CubicSyntheticRoots.SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠0) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤m) (hcard : (K-1)*L<R*S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      CubicSyntheticRoots.numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) →
      CubicSyntheticRoots.numericDet A (choices d)=0)
    (h : ∀ r<R,∀ w<S2+L-1,
      ((CubicSyntheticRoots.rowsRaw K L).map (fun q =>
        coef q.1 q.2*(choose (r*m+w) q.1.val:F)*(a1^r*a2^w)^q.2.val)).sum=0) :
    ∀ i j,coef i j=0 := by
  let pos := CubicCapacity.rect R S2
  have hnd : pos.Nodup := CubicLaurentWindow.rect_nodup R S2
  have hsz : (K-1)*L<pos.length := by simpa only [pos,CubicLaurentWindow.rect_length] using hcard
  have hb : ∀ p∈pos,p.1<R ∧ p.2<S2 := by
    intro p mem
    exact (CubicLaurentWindow.rect_member p.1 p.2 R S2).mp mem
  have hpow : Function.Injective fun j : Fin L => a2^j.val := by
    intro i j e
    exact Fin.ext (CubicOrderedAlgebra.cubic_ratio_powers_injective u s a2 hu hs ratio e)
  obtain ⟨a2p,_⟩ := CubicOrderedAlgebra.cubic_ratio_positive_ne_one u s a2 hu hs ratio
  exact CubicSyntheticRoots.laurent_raw_matrix_rows_independent choose coef choose0 chooseEmpty chooseStep
    a1 a2 m R S2 pos choices hnat h1 (Preorder.ne_of_gt a2p) hpow hnd hms hsz hb hleft hker h

end CubicOrderedRankAdapter

#print axioms CubicOrderedRankAdapter.full_rectangle_laurent_binomial_rows
