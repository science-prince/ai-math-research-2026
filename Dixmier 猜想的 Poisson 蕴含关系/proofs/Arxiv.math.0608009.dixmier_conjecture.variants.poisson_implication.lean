import FormalConjectures.Arxiv.«math.0608009».DixmierConjecture

/-
# The Poisson conjecture implies the Dixmier conjecture

Adjamagbo and van den Essen, Theorem 7, https://arxiv.org/abs/math/0608009.
Formal Conjectures, Arxiv/math.0608009/DixmierConjecture.lean, line 148.
Original Lean proof by @bosebaer123, PR #283605, blob 51499c52fc3949be183bb8ef591f06e96bb2c306.
https://github.com/lefttosolve2/open-math-agents/pull/283605
Shortened and modified by @science-prince. The kernel test now works in both characteristics.
Two-sided substitution identities transfer through the ultraproduct, giving bounded polynomial
inverses directly. Power degree and nonvanishing are proved simultaneously.
The PBW transport lemmas share a single set of normal ordering identities.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0

We construct an ordered polynomial model for the Weyl algebra over every commutative
ring. In prime characteristic, commutator tests exhibit the images of the bounded
monomials as a basis over the center. Dividing commutators before reduction recovers
the negative Poisson bracket on the center, by Wilson's theorem.

The hypothesis over all characteristic-zero fields supplies a uniform inverse degree
bound by an ultraproduct argument. If a generator were missing from the image, a
separating linear functional would give a finite obstruction to this bound after
specialization to a sufficiently large prime. This also covers zero generators.
-/

open Filter MvPolynomial WeylAlgebra Arxiv.«math.0608009»

namespace OMA.PoissonToDixmier

/-- Positions and momenta, their commutative symbols, and their quantization. -/
abbrev Phase (n : ℕ) := Fin n ⊕ Fin n
abbrev Symb (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Phase n) R
abbrev WAlg (R : Type) [CommRing R] (n : ℕ) := WeylAlgebra R (Fin n)

section Normal

variable {n : ℕ} {R : Type} [CommRing R]

open scoped IsMulCommutative in
/-- Order all position generators before the momentum generators. Their left and right
multiplication operators commute, so ordinary polynomial evaluation suffices. -/
lemma normal_order (R : Type) [CommRing R] (n : ℕ) :
    ∃ N : Symb n R →ₗ[R] WAlg R n,
      (∀ a, N (C a) = algebraMap R _ a) ∧
      (∀ f i, N (f * X (Sum.inl i)) = of R (Sum.inl i) * N f) ∧
      (∀ f i, N (f * X (Sum.inr i)) = N f * of R (Sum.inr i)) := by
  let W := WAlg R n
  let Z : Phase n → Module.End R W :=
    Sum.elim (fun i => LinearMap.mulLeft R (of R (Sum.inl i)))
             (fun i => LinearMap.mulRight R (of R (Sum.inr i)))
  have hc : ∀ a ∈ Set.range Z, ∀ b ∈ Set.range Z, a * b = b * a := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases i with i|i <;> rcases j with j|j
    · apply LinearMap.ext
      intro x
      change of R (Sum.inl i) * (of R (Sum.inl j) * x) = of R (Sum.inl j) * (of R (Sum.inl i) * x)
      rw [← mul_assoc, of_inl_mul_comm, mul_assoc]
    · exact LinearMap.commute_mulLeft_right _ _
    · exact (LinearMap.commute_mulLeft_right _ _).symm
    · apply LinearMap.ext
      intro x
      change x * of R (Sum.inr j) * of R (Sum.inr i) = x * of R (Sum.inr i) * of R (Sum.inr j)
      rw [mul_assoc, of_inr_mul_comm, ← mul_assoc]
  let S := Algebra.adjoin R (Set.range Z)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin R hc
  let t (i) : S := ⟨Z i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let E : Symb n R →ₐ[R] Module.End R W := S.val.comp (aeval t)
  have hx (i) : E (X i) = Z i := by simp only [E, AlgHom.comp_apply, aeval_X]; rfl
  refine ⟨{ toFun := fun f => E f 1
            map_add' := fun a b => by rw [map_add]; rfl
            map_smul' := fun a b => by rw [map_smul]; rfl }, ?_, ?_, ?_⟩
  · intro a
    change E (algebraMap R _ a) 1 = _
    rw [AlgHom.commutes]
    exact (Algebra.algebraMap_eq_smul_one a).symm
  · intro f i
    change E (f * X _) 1 = of R _ * E f 1
    rw [mul_comm, map_mul, hx]
    rfl
  · intro f i
    change E (f * X _) 1 = E f 1 * of R _
    rw [mul_comm, map_mul, hx]
    rfl

variable (N : Symb n R →ₗ[R] WAlg R n)
    (hC : ∀ a, N (C a) = algebraMap R _ a)
    (hx : ∀ f i, N (f * X (Sum.inl i)) = of R (Sum.inl i) * N f)
    (hy : ∀ f i, N (f * X (Sum.inr i)) = N f * of R (Sum.inr i))

include hC hx hy in
lemma normal_dx (i : Fin n) (f : Symb n R) :
    N (pderiv (Sum.inl i) f) = N f * of R (Sum.inr i) - of R (Sum.inr i) * N f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, hC, Algebra.commutes, sub_self]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, add_mul, mul_add]; abel
  | mul_X f j hf =>
    rw [pderiv_mul]
    rcases j with j|j
    · by_cases h : j = i
      · subst j
        rw [pderiv_X_self, mul_one, map_add, hx, hx, hf, mul_sub, ← mul_assoc,
          ← mul_assoc, of_inl_mul_of_inr_self, add_mul, one_mul, ← mul_assoc]
        abel
      · rw [pderiv_X_of_ne (by simpa using h), mul_zero, add_zero, hx, hx, hf,
          mul_sub, ← mul_assoc, ← mul_assoc, of_inl_mul_of_inr_of_ne R h, mul_assoc, mul_assoc]
    · rw [pderiv_X_of_ne (by simp), mul_zero, add_zero, hy, hy, hf, sub_mul,
        mul_assoc, of_inr_mul_comm, ← mul_assoc, mul_assoc (of R (Sum.inr i))]

include hC hx hy in
lemma normal_dy (i : Fin n) (f : Symb n R) :
    N (pderiv (Sum.inr i) f) = of R (Sum.inl i) * N f - N f * of R (Sum.inl i) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, hC, Algebra.commutes, sub_self]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, add_mul, mul_add]; abel
  | mul_X f j hf =>
    rw [pderiv_mul]
    rcases j with j|j
    · rw [pderiv_X_of_ne (by simp), mul_zero, add_zero, hx, hx, hf, mul_sub,
        ← mul_assoc, of_inl_mul_comm, mul_assoc, mul_assoc]
    · by_cases h : j = i
      · subst j
        rw [pderiv_X_self, mul_one, map_add, hy, hy, hf, sub_mul, mul_assoc,
          mul_assoc, of_inl_mul_of_inr_self, mul_add, mul_one, mul_assoc]
        abel
      · rw [pderiv_X_of_ne (by simpa using h), mul_zero, add_zero, hy, hy, hf,
          sub_mul, mul_assoc, mul_assoc, of_inl_mul_of_inr_of_ne R (Ne.symm h), ← mul_assoc, ← mul_assoc]


/-- Left multiplication by the generators suffices for induction on the whole algebra. -/
lemma word_induction (P : WAlg R n → Prop)
    (scalar : ∀ a, P (algebraMap R _ a)) (add : ∀ a b, P a → P b → P (a + b))
    (scale : ∀ r : R, ∀ a, P a → P (r • a))
    (mul : ∀ x a, P a → P (of R x * a)) (a : WAlg R n) : P a := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R (Fin n)) a
  let π := mkAlgHom R (Fin n)
  have aux (b : FreeAlgebra R (Phase n)) :
      ∀ a : WAlg R n, P a → P (π b * a) := by
    induction b using FreeAlgebra.induction with
    | grade0 r =>
      intro a ha
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact scale r a ha
    | grade1 i => exact mul i
    | mul x y hx hy =>
      intro a ha
      rw [map_mul, mul_assoc]
      exact hx _ (hy _ ha)
    | add x y hx hy =>
      intro a ha
      rw [map_add, add_mul]
      exact add _ _ (hx a ha) (hy a ha)
  change P (π b)
  simpa only [map_one, mul_one] using aux b _ (scalar 1)

include hC hx hy in
lemma normal_surj : Function.Surjective N := by
  refine word_induction (fun a => ∃ f, N f = a) (fun a => ⟨C a, hC a⟩) ?_ ?_ ?_
  · rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f + g, map_add N f g⟩
  · rintro r _ ⟨f,rfl⟩
    exact ⟨r • f, map_smul N r f⟩
  · rintro (i|i) _ ⟨f,rfl⟩
    · exact ⟨_, hx f i⟩
    · refine ⟨f * X (Sum.inr i) - pderiv (Sum.inl i) f, ?_⟩
      rw [map_sub, hy, normal_dx N hC hx hy, sub_sub_cancel]

lemma deriv_smaller {σ : Type} (f : MvPolynomial σ R) (i : σ)
    (h : 0 < f.totalDegree) : (pderiv i f).totalDegree < f.totalDegree := by
  classical
  apply Finset.sup_lt_iff h |>.mpr
  intro m hm
  have hn := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have hh : Finsupp.degree (m + Finsupp.single i 1) ≤ f.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  rw [map_add, Finsupp.degree_single] at hh
  exact hh

lemma constant_of_deriv_zero {σ K : Type} [Field K] [CharZero K] (f : MvPolynomial σ K)
    (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : m = 0
  · subst m; simp
  rw [if_neg (Ne.symm hm)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (⇑m) ≠ ⇑(0 : σ →₀ ℕ) from
    fun e => hm (DFunLike.coe_injective e))
  have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have eq := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h, coeff_zero, tsub_add_cancel_of_le hl] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))


end Normal

section Kernel

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R →ₗ[R] WAlg R n)
    (hC : ∀ a, N (C a) = algebraMap R _ a)
    (hx : ∀ f i, N (f * X (Sum.inl i)) = of R (Sum.inl i) * N f)
    (hy : ∀ f i, N (f * X (Sum.inr i)) = N f * of R (Sum.inr i))

include hC hx hy in
/-- A nonzero symbol of minimal degree killed by a homomorphism would have
all partial derivatives zero. This criterion is independent of the characteristic. -/
lemma kernel_test (φ : WAlg R n →ₐ[R] WAlg R n)
    (test : ∀ f, (∀ i, pderiv i f = 0) → φ (N f) = 0 → f = 0) :
    Function.Injective φ := by
  have kill (f) (hf : φ (N f) = 0) : f = 0 := by
    induction f using WellFounded.induction (measure totalDegree).wf with
    | h f ih =>
      refine test f (fun i => ?_) hf
      by_cases h : f.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]
      apply ih _ (deriv_smaller _ i (Nat.pos_of_ne_zero h))
      rcases i with i|i
      · rw [normal_dx N hC hx hy, map_sub, map_mul, map_mul, hf, zero_mul, mul_zero, sub_zero]
      · rw [normal_dy N hC hx hy, map_sub, map_mul, map_mul, hf, zero_mul, mul_zero, sub_zero]
  intro a b hab
  obtain ⟨f,hf⟩ := normal_surj N hC hx hy (a-b)
  have hz := kill f (by rw [hf,map_sub,hab,sub_self])
  exact sub_eq_zero.mp (hf.symm.trans (by rw [hz,map_zero]))

end Kernel

section PBW

variable {n : ℕ} {R : Type} [CommRing R]

lemma weyl_lift {A : Type} [Ring A] [Algebra R A]
    (t : Phase n → A)
    (hxx : ∀ i j, t (.inl i) * t (.inl j) = t (.inl j) * t (.inl i))
    (hyy : ∀ i j, t (.inr i) * t (.inr j) = t (.inr j) * t (.inr i))
    (hxy : ∀ i j, i ≠ j → t (.inl i) * t (.inr j) = t (.inr j) * t (.inl i))
    (h1 : ∀ i, t (.inl i) * t (.inr i) = t (.inr i) * t (.inl i) + 1) :
    ∃ F : WAlg R n →ₐ[R] A, ∀ i, F (of R i) = t i := by
  have hr : ∀ ⦃a b⦄, WeylAlgebra.Rel R (Fin n) a b →
      FreeAlgebra.lift R t a = FreeAlgebra.lift R t b := by
    intro a b hab
    cases hab with
    | inl_mul_comm i j => simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hxx i j
    | inr_mul_comm i j => simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hyy i j
    | inl_mul_inr_of_ne h =>
      simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hxy _ _ h
    | inl_mul_inr_self i =>
      simpa only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply] using h1 i
  refine ⟨RingQuot.liftAlgHom R ⟨_, hr⟩, fun i => ?_⟩
  exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ hr _).trans (FreeAlgebra.lift_ι_apply (R := R) t i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/290066acca1/proofs/mo-244098.lean#L1388
lemma mixed_derivatives {σ : Type} (i j : σ) (f : MvPolynomial σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  by_cases hij : i = j
  · subst i; rfl
  · ext d
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
    ring

/-- The extra polynomial variables remember the exponents even in positive characteristic. -/
lemma polynomial_model (R : Type) [CommRing R] (n : ℕ) :
    ∃ F : WAlg R n →ₐ[R] Module.End R (Symb n R),
      (∀ i g, F (of R (.inl i)) g = X (.inl i) * g) ∧
      (∀ i g, F (of R (.inr i)) g = X (.inr i) * g - pderiv (.inl i) g) := by
  let P := Symb n R
  let M (i : Phase n) : Module.End R P := LinearMap.mulLeft R (X i)
  let t : Phase n → Module.End R P :=
    Sum.elim (fun i => M (.inl i)) (fun i => M (.inr i) - (pderiv (.inl i)).toLinearMap)
  have hl (i : Fin n) (g : P) : t (.inl i) g = X (.inl i) * g := rfl
  have hr (i : Fin n) (g : P) : t (.inr i) g = X (.inr i) * g - pderiv (.inl i) g := rfl
  suffices ∃ F : WAlg R n →ₐ[R] Module.End R P, ∀ i, F (of R i) = t i by
    obtain ⟨F, hF⟩ := this
    exact ⟨F, fun i g => by rw [hF, hl], fun i g => by rw [hF, hr]⟩
  apply weyl_lift
  · intro i j
    apply LinearMap.ext
    intro g
    simp only [Module.End.mul_apply, hl, mul_left_comm]
  · intro i j
    apply LinearMap.ext
    intro g
    simp only [Module.End.mul_apply, hr, map_sub]
    rw [pderiv_mul, pderiv_mul, pderiv_X_of_ne (by simp), pderiv_X_of_ne (by simp), mixed_derivatives]
    ring
  · intro i j hij
    apply LinearMap.ext
    intro g
    simp only [Module.End.mul_apply, hl, hr]
    rw [pderiv_mul, pderiv_X_of_ne (by simpa using hij)]
    ring
  · intro i
    apply LinearMap.ext
    intro g
    simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, hl, hr]
    rw [pderiv_mul, pderiv_X_self]
    ring

/-- The three normal ordering identities used to transport the PBW model. -/
structure OrderingRules (N : Symb n R ≃ₗ[R] WAlg R n) : Prop where
  scalar : ∀ a, N (C a) = algebraMap R _ a
  pos : ∀ f i, N (f * X (Sum.inl i)) = of R (Sum.inl i) * N f
  mom : ∀ f i, N (f * X (Sum.inr i)) = N f * of R (Sum.inr i)

lemma pbw (R : Type) [CommRing R] (n : ℕ) :
    ∃ N : Symb n R ≃ₗ[R] WAlg R n,
      OrderingRules N := by
  obtain ⟨N, hC, hx, hy⟩ := normal_order R n
  obtain ⟨F, hl, hr⟩ := polynomial_model R n
  have h (f g : Symb n R) (hg : ∀ i, pderiv (.inl i) g = 0) :
      F (N f) g = f * g := by
    induction f using MvPolynomial.induction_on generalizing g with
    | C a =>
      rw [hC, AlgHom.commutes]
      exact smul_eq_C_mul g a
    | add f f' hf hf' => rw [map_add, map_add, LinearMap.add_apply, hf _ hg, hf' _ hg, add_mul]
    | mul_X f j hf =>
      rcases j with i|i
      · rw [hx, map_mul, Module.End.mul_apply, hl, hf _ hg, mul_left_comm, mul_assoc]
      · rw [hy, map_mul, Module.End.mul_apply, hr, hg, sub_zero, hf, mul_assoc]
        intro j
        rw [pderiv_mul, pderiv_X_of_ne (by simp), hg, mul_zero, zero_mul, add_zero]
  have hi : Function.Injective N := by
    have e (f) : F (N f) 1 = f := by simpa using h f 1 (fun _ => pderiv_one)
    exact Function.LeftInverse.injective (g := fun w => F w 1) e
  exact ⟨LinearEquiv.ofBijective N ⟨hi, normal_surj N hC hx hy⟩, ⟨hC, hx, hy⟩⟩

end PBW

section BaseChange

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

lemma weyl_map (r : R →+* S) (n : ℕ) :
    ∃ t : WAlg R n →+* WAlg S n,
      (∀ a, t (algebraMap R _ a) = algebraMap S _ (r a)) ∧ (∀ i, t (of R i) = of S i) := by
  let := Algebra.compHom (WAlg S n) r
  obtain ⟨t, ht⟩ := weyl_lift (R := R) (n := n) (of S)
    (of_inl_mul_comm S) (of_inr_mul_comm S) (fun _ _ => of_inl_mul_of_inr_of_ne S)
    (of_inl_mul_of_inr_self S)
  exact ⟨t.toRingHom, t.commutes, ht⟩

lemma normal_X
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    (v) : N (X v) = of R v := by
  have he : N 1 = 1 := by simpa using oN.scalar 1
  rcases v with i|i
  · simpa only [one_mul, he, mul_one] using oN.pos 1 i
  · simpa only [one_mul, he] using oN.mom 1 i

lemma normal_map
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (M : Symb n S ≃ₗ[S] WAlg S n)
    (oN : OrderingRules N)
    (oM : OrderingRules M)
    (r : R →+* S) (t : WAlg R n →+* WAlg S n)
    (tc : ∀ a, t (algebraMap R _ a) = algebraMap S _ (r a))
    (tv : ∀ i, t (of R i) = of S i)
    (g : Symb n R) : t (N g) = M (MvPolynomial.map r g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [map_C, oN.scalar, oM.scalar, tc]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul (MvPolynomial.map r), map_X]
    rcases j with i|i
    · rw [oN.pos, oM.pos, map_mul, hf, tv]
    · rw [oN.mom, oM.mom, map_mul, hf, tv]

lemma extend_weyl (r : R →+* S) (t : WAlg R n →+* WAlg S n)
    (tc : ∀ a, t (algebraMap R _ a) = algebraMap S _ (r a))
    (tv : ∀ i, t (of R i) = of S i)
    (φ : WAlg R n →ₐ[R] WAlg R n) :
    ∃ ψ : WAlg S n →ₐ[S] WAlg S n, ∀ x, ψ (t x) = t (φ x) := by
  let a i := t (φ (of R i))
  have h (x y z w : WAlg R n) (e : x * y = z * w) :
      t (φ x) * t (φ y) = t (φ z) * t (φ w) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e]
  have h1 (i) : a (.inl i) * a (.inr i) = a (.inr i) * a (.inl i) + 1 := by
    simpa only [a, map_mul, map_add, map_one] using
      congrArg (fun x => t (φ x)) (of_inl_mul_of_inr_self (σ := Fin n) R i)
  obtain ⟨ψ,hψ⟩ := weyl_lift (R := S) a
    (fun i j => h _ _ _ _ (of_inl_mul_comm R i j))
    (fun i j => h _ _ _ _ (of_inr_mul_comm R i j))
    (fun i j hij => h _ _ _ _ (of_inl_mul_of_inr_of_ne R hij)) h1
  refine ⟨ψ, word_induction (fun x => ψ (t x) = t (φ x)) ?_ ?_ ?_ ?_⟩
  · intro a; rw [tc, AlgHom.commutes, AlgHom.commutes, tc]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a x hx; simp only [Algebra.smul_def, map_mul, tc, AlgHom.commutes, hx]
  · intro i x hx; simp only [map_mul, tv, hψ, hx, a]

lemma descend_weyl (t : WAlg R n →+* WAlg S n)
    (ht : Function.Injective t)
    (r : R →+* S) (tc : ∀ a, t (algebraMap R _ a) = algebraMap S _ (r a))
    (tv : ∀ i, t (of R i) = of S i)
    (φ : WAlg S n →ₐ[S] WAlg S n)
    (a : Phase n → WAlg R n)
    (ha : ∀ i, t (a i) = φ (of S i)) :
    ∃ ψ : WAlg R n →ₐ[R] WAlg R n,
      (∀ i, ψ (of R i) = a i) ∧ ∀ x, t (ψ x) = φ (t x) := by
  have h1 (i) : a (.inl i) * a (.inr i) = a (.inr i) * a (.inl i) + 1 := by
    apply ht
    rw [map_mul, map_add, map_mul, map_one, ha, ha, ← map_mul, ← map_mul,
      of_inl_mul_of_inr_self, map_add, map_one]
  obtain ⟨ψ,hψ⟩ := weyl_lift (R := R) a
    (fun i j => ht (by rw [map_mul, map_mul, ha, ha, ← map_mul, ← map_mul, of_inl_mul_comm]))
    (fun i j => ht (by rw [map_mul, map_mul, ha, ha, ← map_mul, ← map_mul, of_inr_mul_comm]))
    (fun i j hij => ht (by rw [map_mul, map_mul, ha, ha, ← map_mul, ← map_mul,
      of_inl_mul_of_inr_of_ne S hij])) h1
  refine ⟨ψ, hψ, word_induction (fun x => t (ψ x) = φ (t x)) ?_ ?_ ?_ ?_⟩
  · intro a; rw [tc, AlgHom.commutes, AlgHom.commutes, tc]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a x hx; simp only [Algebra.smul_def, map_mul, tc, AlgHom.commutes, hx]
  · intro i x hx; simp only [map_mul, tv, hψ, hx, ha]

end BaseChange

section Degree

variable {σ : Type} {k : Type} [Field k]

lemma degree_disjoint {f g : MvPolynomial σ k} (h : Disjoint f.support g.support) :
    (f + g).totalDegree = max f.totalDegree g.totalDegree := by
  classical
  have hs : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq h
  rw [totalDegree, hs, Finset.sup_union]
  rfl

lemma low_add {f g : MvPolynomial σ k} {a b d : ℕ}
    (hf : f = 0 ∨ f.totalDegree < a) (hg : g = 0 ∨ g.totalDegree < b)
    (ha : a ≤ d) (hb : b ≤ d) : f + g = 0 ∨ (f + g).totalDegree < d := by
  by_cases hd : d = 0
  · have hf0 : f = 0 := hf.resolve_right (by omega)
    have hg0 : g = 0 := hg.resolve_right (by omega)
    exact Or.inl (by rw [hf0,hg0,add_zero])
  right
  apply lt_of_le_of_lt (totalDegree_add _ _)
  apply max_lt
  · rcases hf with rfl|h
    · simpa using Nat.pos_of_ne_zero hd
    exact h.trans_le ha
  · rcases hg with rfl|h
    · simpa using Nat.pos_of_ne_zero hd
    exact h.trans_le hb

lemma low_mul_X {f : MvPolynomial σ k} {a : ℕ} (i : σ)
    (hf : f = 0 ∨ f.totalDegree < a) :
    f * X i = 0 ∨ (f * X i).totalDegree < a + 1 := by
  rcases hf with rfl|h
  · exact Or.inl (zero_mul _)
  exact Or.inr ((totalDegree_mul _ _).trans_lt (by rw [totalDegree_X]; omega))

lemma top_eq {f g : MvPolynomial σ k}
    (h : f - g = 0 ∨ (f - g).totalDegree < g.totalDegree) :
    f.totalDegree = g.totalDegree := by
  rcases h with h|h
  · rw [sub_eq_zero.mp h]
  simpa only [sub_add_cancel] using totalDegree_add_eq_right_of_totalDegree_lt h

variable {n : ℕ}
    (N : Symb n k ≃ₗ[k] WAlg k n)
    (oN : OrderingRules N)

include oN in
set_option maxHeartbeats 900000 in
/-- Commuting a generator past an ordered word only changes lower-degree terms. -/
lemma lower_terms (g f : Symb n k) :
    N.symm (N f * N g) - f * g = 0 ∨
    (N.symm (N f * N g) - f * g).totalDegree < f.totalDegree + g.totalDegree := by
  classical
  induction g using MvPolynomial.induction_on'' generalizing f with
  | C a =>
    left
    rw [oN.scalar, ← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearEquiv.symm_apply_apply,
      smul_eq_C_mul, mul_comm, sub_self]
  | monomial_add m a g hm ha hg hm' =>
    rw [map_add, mul_add, map_add, mul_add, add_sub_add_comm,
      degree_disjoint (disjoint_support_monomial hm ha)]
    exact low_add (hm' f) (hg f) (Nat.add_le_add_left (le_max_left _ _) _)
      (Nat.add_le_add_left (le_max_right _ _) _)
  | mul_X g j ih =>
    by_cases hg : g = 0
    · left; simp [hg]
    rw [totalDegree_mul_of_isDomain hg (X_ne_zero _), totalDegree_X, ← add_assoc]
    rcases j with i|i
    · let D := pderiv (Sum.inr i) f
      have hd : N D = of k (.inl i) * N f - N f * of k (.inl i) :=
        normal_dy N.toLinearMap oN.scalar oN.pos oN.mom i f
      have e : N.symm (N f * N (g * X (.inl i))) - f * (g * X (.inl i)) =
          (N.symm (N f * N g) - f * g) * X (.inl i) + -N.symm (N D * N g) := by
        apply N.injective
        rw [map_sub, LinearEquiv.apply_symm_apply, oN.pos, ← mul_assoc, ← sub_sub_cancel
          (of k (.inl i) * N f) (N f * of k (.inl i)), ← hd, sub_mul, mul_assoc,
          ← mul_assoc f, oN.pos, map_add, oN.pos, map_sub, LinearEquiv.apply_symm_apply,
          map_neg, LinearEquiv.apply_symm_apply, mul_sub]
        abel
      rw [e]
      refine low_add (b := f.totalDegree + g.totalDegree + 1) (low_mul_X _ (ih f)) ?_ le_rfl le_rfl
      by_cases hD : D = 0
      · left; simp [hD]
      right
      rw [totalDegree_neg]
      have hdf : D.totalDegree < f.totalDegree := by
        apply deriv_smaller
        by_contra! h
        have h0 := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
        exact hD (by unfold D; rw [h0, pderiv_C])
      have hh := ih D
      rw [← totalDegree_mul_of_isDomain hD hg] at hh
      rw [top_eq hh, totalDegree_mul_of_isDomain hD hg]
      omega
    · have e : N.symm (N f * N (g * X (.inr i))) - f * (g * X (.inr i)) =
          (N.symm (N f * N g) - f * g) * X (.inr i) := by
        apply N.injective
        rw [map_sub, LinearEquiv.apply_symm_apply, oN.mom, ← mul_assoc f, oN.mom, oN.mom, map_sub,
          LinearEquiv.apply_symm_apply, sub_mul, mul_assoc]
      rw [e]
      exact low_mul_X _ (ih f)

include oN in
lemma power_degree (a : WAlg k n) (m : ℕ) :
    (N.symm (a ^ m)).totalDegree = (N.symm a).totalDegree * m := by
  have ho : N 1 = 1 := by simpa using oN.scalar 1
  by_cases ha : a = 0
  · subst a
    cases m with
    | zero => rw [pow_zero, ← ho, LinearEquiv.symm_apply_apply, totalDegree_one, mul_zero]
    | succ m => simp
  have h2 : N.symm a ≠ 0 := fun h => ha (N.symm.injective (h.trans (map_zero _).symm))
  suffices N.symm (a ^ m) ≠ 0 ∧
      (N.symm (a ^ m)).totalDegree = (N.symm a).totalDegree * m from this.2
  induction m with
  | zero => rw [pow_zero, ← ho, LinearEquiv.symm_apply_apply, totalDegree_one, mul_zero]; exact ⟨one_ne_zero,rfl⟩
  | succ m ih =>
    obtain ⟨h1,deg⟩ := ih
    have h := lower_terms N oN (N.symm a) (N.symm (a^m))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      ← totalDegree_mul_of_isDomain h1 h2] at h
    rw [pow_succ, Nat.mul_succ, ← deg]
    refine ⟨fun hz => ?_, (top_eq h).trans (totalDegree_mul_of_isDomain h1 h2)⟩
    rw [hz, zero_sub, totalDegree_neg] at h
    exact mul_ne_zero h1 h2 (neg_eq_zero.mp (h.resolve_right (lt_irrefl _)))

end Degree

section Center

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)

include oN in
lemma normal_xpow (i : Fin n) (f : Symb n R) (p : ℕ) :
    N (f * X (.inl i) ^ p) = of R (.inl i) ^ p * N f := by
  induction p with
  | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
  | succ p ih => rw [pow_succ, ← mul_assoc, oN.pos, ih, ← mul_assoc, ← pow_succ']

include oN in
lemma normal_ypow (i : Fin n) (f : Symb n R) (p : ℕ) :
    N (f * X (.inr i) ^ p) = N f * of R (.inr i) ^ p := by
  induction p with
  | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
  | succ p ih => rw [pow_succ, ← mul_assoc, oN.mom, ih, mul_assoc, ← pow_succ]

include oN in
lemma normal_power (v) (p : ℕ) : N (X v ^ p) = of R v ^ p := by
  have he : N 1 = 1 := by simpa using oN.scalar 1
  rcases v with i|i
  · simpa only [one_mul, he, mul_one] using normal_xpow N oN i 1 p
  · simpa only [one_mul, he] using normal_ypow N oN i 1 p

variable (p : ℕ) [CharP R p]

lemma deriv_expand {σ : Type} (f : MvPolynomial σ R) (i : σ) :
    pderiv i (expand p f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, pderiv_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, zero_add]
  | mul_X f j hf =>
    rw [map_mul, expand_X, pderiv_mul, hf, pderiv_pow, CharP.cast_eq_zero (MvPolynomial σ R) p]
    simp

include oN in
lemma normal_central (f : Symb n R) :
    N f ∈ Subalgebra.center R (WAlg R n) ↔ ∀ i, pderiv i f = 0 := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h i
    apply N.injective
    rw [map_zero]
    rcases i with i|i
    · exact (normal_dx N.toLinearMap oN.scalar oN.pos oN.mom i f).trans (sub_eq_zero.mpr (h _).symm)
    · exact (normal_dy N.toLinearMap oN.scalar oN.pos oN.mom i f).trans (sub_eq_zero.mpr (h _))
  · intro h
    refine word_induction (fun x => x * N f = N f * x) (fun a => Algebra.commutes a _) ?_ ?_ ?_
    · intro a b ha hb; rw [add_mul, mul_add, ha, hb]
    · intro r a ha; rw [smul_mul_assoc, mul_smul_comm, ha]
    · intro i a ha
      have hi : of R i * N f = N f * of R i := by
        rcases i with j|j
        · exact sub_eq_zero.mp ((normal_dy N.toLinearMap oN.scalar oN.pos oN.mom j f).symm.trans
            (by rw [h, map_zero]))
        · exact (sub_eq_zero.mp ((normal_dx N.toLinearMap oN.scalar oN.pos oN.mom j f).symm.trans
            (by rw [h, map_zero]))).symm
      rw [mul_assoc, ha, ← mul_assoc, hi, mul_assoc]

include oN in
lemma expand_central (f : Symb n R) :
    N (expand p f) ∈ Subalgebra.center R (WAlg R n) :=
  (normal_central N oN _).mpr (deriv_expand p f)

include oN in
lemma normal_expand_mul (f g : Symb n R) :
    N (expand p f * g) = N (expand p f) * N g := by
  have hc := Subalgebra.mem_center_iff.mp (expand_central N oN p f)
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [mul_comm, ← smul_eq_C_mul, map_smul, oN.scalar, Algebra.smul_def, Algebra.commutes]
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | mul_X g i hg =>
    rw [← mul_assoc]
    rcases i with i|i
    · rw [oN.pos, oN.pos, hg, ← mul_assoc, hc, mul_assoc]
    · rw [oN.mom, oN.mom, hg, mul_assoc]

end Center

section Expand

variable {σ R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

lemma unit_of_ndvd (a : ℕ) (ha : ¬ p ∣ a) : IsUnit (a : R) := by
  have hc := (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).mpr ha
  have hu := (ZMod.isUnit_iff_coprime a p).mpr hc.symm
  simpa only [map_natCast] using hu.map (ZMod.castHom (dvd_refl p) R)

lemma exponent_split [Finite σ] (d : σ →₀ ℕ) :
    ∃ b c : σ →₀ ℕ, d = p • b + c ∧ ∀ i, c i < p := by
  let b := Finsupp.equivFunOnFinite.symm fun i => d i / p
  let c := Finsupp.equivFunOnFinite.symm fun i => d i % p
  refine ⟨b,c,?_,fun i => Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  ext i
  rw [Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul]
  exact (Nat.div_add_mod (d i) p).symm

lemma compress [Finite σ] (f : MvPolynomial σ R) (hf : ∀ i, pderiv i f = 0) :
    ∃ g, expand p g = f := by
  classical
  have support_div (m : σ →₀ ℕ) (hm : m ∈ f.support) (i : σ) : p ∣ m i := by
    by_contra hn
    have hu := unit_of_ndvd (R := R) p (m i) hn
    have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (fun h => hn (h ▸ dvd_zero p)))
    have eq := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
    rw [hf, coeff_zero, tsub_add_cancel_of_le hl, ← Nat.cast_succ] at eq
    have em : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      simpa using congrArg (fun d : σ →₀ ℕ => d i) (tsub_add_cancel_of_le hl)
    rw [Nat.succ_eq_add_one, em] at eq
    exact mem_support_iff.mp hm (hu.mul_left_inj.mp (eq.symm.trans (zero_mul _).symm))
  let b (m : σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => m i / p)
  refine ⟨∑ m ∈ f.support, monomial (b m) (coeff m f), ?_⟩
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have eb : p • b m = m := by
    ext i
    rw [Finsupp.nsmul_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (support_div m hm i)
  rw [expand_monomial, eb]

end Expand

section Split

variable {R W I : Type} [CommRing R] [Ring W] [Algebra R W] [DecidableEq I]

/-- Triangular coefficient tests can be turned into exact tests by eliminating one
maximal-degree term at a time. The tests take values in the algebra itself. -/
lemma exact_tests (u : I → W) (d : I → ℕ)
    (test : ∀ i, ∃ l : W →ₗ[Subalgebra.center R W] W,
      ∀ j, d j ≤ d i → l (u j) = if i = j then 1 else 0)
    (s : Finset I) : ∀ i ∈ s, ∃ l : W →ₗ[Subalgebra.center R W] W,
      ∀ j ∈ s, l (u j) = if i = j then 1 else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s d ⟨i,hi⟩
    obtain ⟨lm,elm⟩ := test m
    by_cases h : i = m
    · subst i; exact ⟨lm, fun j hj => elm j (hmax j hj)⟩
    obtain ⟨l,el⟩ := ih _ (Finset.erase_ssubset hm) i (Finset.mem_erase.mpr ⟨h,hi⟩)
    refine ⟨l - (LinearMap.mulRight (Subalgebra.center R W) (l (u m))).comp lm, ?_⟩
    intro j hj
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, elm _ (hmax _ hj)]
    by_cases e : j = m
    · subst j; rw [if_pos rfl, one_mul, sub_self, if_neg h]
    · rw [if_neg (Ne.symm e), zero_mul, sub_zero, el j (Finset.mem_erase.mpr ⟨e,hj⟩)]

variable [Fintype I]

lemma get_coefficient (u : I → W) (i : I) (l : W →ₗ[Subalgebra.center R W] W)
    (hl : ∀ j, l (u j) = if i = j then 1 else 0)
    (a : I → Subalgebra.center R W) : l (∑ j, a j • u j) = (a i : W) := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, hl, if_pos rfl]
    change (a i : W) * 1 = _
    rw [mul_one]
  · intro j _ h
    rw [map_smul, hl, if_neg (Ne.symm h), smul_zero]
  · simp

set_option maxHeartbeats 600000 in
lemma change_basis (u v : I → W) (o : I) (ho : u o = 1)
    (gen : ∀ x : W, ∃ a : I → Subalgebra.center R W, ∑ i, a i • u i = x)
    (hu : ∀ i, ∃ l : W →ₗ[Subalgebra.center R W] W,
      ∀ j, l (u j) = if i = j then 1 else 0)
    (hv : ∀ i, ∃ l : W →ₗ[Subalgebra.center R W] W,
      ∀ j, l (v j) = if i = j then 1 else 0) :
    ∀ x : W, ∃ a : I → Subalgebra.center R W, ∑ i, a i • v i = x := by
  let Z := Subalgebra.center R W
  let col (b : I → W) : (I → Z) →ₗ[Z] W :=
    { toFun := fun a => ∑ i, a i • b i
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum] }
  have inj : Function.Injective (col u) := by
    intro a b h
    funext i
    obtain ⟨l,hl⟩ := hu i
    exact Subtype.ext ((get_coefficient u i l hl a).symm.trans
      ((congrArg l h).trans (get_coefficient u i l hl b)))
  let e := LinearEquiv.ofBijective (col u) ⟨inj, gen⟩
  let π := (LinearMap.proj o : (I → Z) →ₗ[Z] Z).comp e.symm.toLinearMap
  have pi_one : π 1 = 1 := by
    obtain ⟨l,hl⟩ := hu o
    have hh := get_coefficient u o l hl (e.symm 1)
    change l (e (e.symm 1)) = _ at hh
    rw [LinearEquiv.apply_symm_apply, ← ho, hl, if_pos rfl, ho] at hh
    exact Subtype.ext hh.symm
  choose L hL using hv
  let P : W →ₗ[Z] (I → Z) := LinearMap.pi fun i => π.comp (L i)
  have he (a) : P (col v a) = a := by
    funext i
    change π (L i (∑ j, a j • v j)) = a i
    rw [get_coefficient v i _ (hL i) a]
    change π ((a i : Z) : W) = a i
    have h : (a i : Z) • (1 : W) = (a i : W) := mul_one _
    rw [← h, map_smul, pi_one, smul_eq_mul, mul_one]
  have hi := OrzechProperty.injective_of_surjective_of_injective e.symm.toLinearMap P
    e.symm.injective (show Function.Surjective P from fun a => ⟨_, he a⟩)
  exact fun x => ⟨P x, hi (he (P x))⟩

end Split

section Tests

variable {R W σ : Type} [CommRing R] [Ring W] [Algebra R W] [DecidableEq σ]
  (p : ℕ) [Fact p.Prime] [CharP R p]

set_option maxHeartbeats 600000 in
lemma triangular_test (u : (σ →₀ ℕ) → W) (h0 : u 0 = 1)
    (diff : ∀ i, ∃ D : W →ₗ[Subalgebra.center R W] W,
      ∀ m : σ →₀ ℕ, D (u m) = m i • u (m - Finsupp.single i 1))
    (m : σ →₀ ℕ) (hm : ∀ i, m i < p) :
    ∃ l : W →ₗ[Subalgebra.center R W] W, ∀ b : σ →₀ ℕ, Finsupp.degree b ≤ Finsupp.degree m →
      l (u b) = if m = b then 1 else 0 := by
  induction m using WellFounded.induction (measure (fun a : σ →₀ ℕ => Finsupp.degree a)).wf with
  | h m ih =>
  by_cases h : m = 0
  · subst m
    refine ⟨LinearMap.id, ?_⟩
    intro b hb
    rw [map_zero, nonpos_iff_eq_zero, Finsupp.degree_eq_zero_iff] at hb
    subst b
    simpa using h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp
    (show (⇑m) ≠ ⇑(0 : σ →₀ ℕ) from fun e => h (DFunLike.coe_injective e))
  have hi' : 0 < m i := Nat.pos_of_ne_zero hi
  let e := Finsupp.single i (1 : ℕ)
  have he : e ≤ m := Finsupp.single_le_iff.mpr hi'
  have deg (a : σ →₀ ℕ) (ha : e ≤ a) : Finsupp.degree (a - e) + 1 = Finsupp.degree a := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le ha)
    rwa [map_add, show Finsupp.degree e = 1 from Finsupp.degree_single i 1] at this
  have lt : Finsupp.degree (m-e) < Finsupp.degree m := Nat.lt_of_succ_le (deg m he).le
  obtain ⟨l,hl⟩ := ih (m-e) lt (fun j => lt_of_le_of_lt ((show m - e ≤ m from tsub_le_self) j) (hm j))
  obtain ⟨D,hD⟩ := diff i
  have hu := unit_of_ndvd (R := R) p (m i) (fun hd =>
    (hm i).not_ge (Nat.le_of_dvd hi' hd))
  let Z := Subalgebra.center R W
  have hz : IsUnit (m i : Z) := by simpa only [map_natCast] using hu.map (algebraMap R Z)
  obtain ⟨c,hc⟩ := hz.exists_left_inv
  refine ⟨c • (l.comp D), ?_⟩
  intro b hb
  rw [LinearMap.smul_apply, LinearMap.comp_apply, hD, map_nsmul]
  by_cases hbi : b i = 0
  · have hn : m ≠ b := by rintro rfl; exact hi hbi
    rw [hbi, zero_smul, smul_zero, if_neg hn]
  have hbe : e ≤ b := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hbi)
  have hle : Finsupp.degree (b-e) ≤ Finsupp.degree (m-e) := by
    have := deg b hbe
    have := deg m he
    omega
  rw [hl _ hle]
  by_cases hmb : m = b
  · subst b
    rw [if_pos rfl, if_pos rfl, ← Nat.cast_smul_eq_nsmul Z, ← mul_smul, hc, one_smul]
  have hn : m - e ≠ b - e := fun heq => hmb (by
    calc m = m - e + e := (tsub_add_cancel_of_le he).symm
         _ = b := by rw [heq, tsub_add_cancel_of_le hbe])
  rw [if_neg hn, smul_zero, smul_zero, if_neg hmb]

end Tests

section WeylTests

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    (ψ : WAlg R n →ₐ[R] WAlg R n)

include oN in
lemma weyl_derivative (i : Phase n) :
    ∃ D : WAlg R n →ₗ[Subalgebra.center R (WAlg R n)]
        WAlg R n,
      ∀ m : (Phase n) →₀ ℕ,
        D (ψ (N (monomial m 1))) = m i • ψ (N (monomial (m - Finsupp.single i 1) 1)) := by
  let Z := Subalgebra.center R (WAlg R n)
  have : SMulCommClass Z (WAlg R n) (WAlg R n) :=
    ⟨fun z a b => by
      change (z : WAlg R n) * (a * b) = a * ((z : WAlg R n) * b)
      rw [← mul_assoc, ← mul_assoc, Subalgebra.mem_center_iff.mp z.property a]⟩
  suffices ∃ D : WAlg R n →ₗ[Z] WAlg R n,
      ∀ f, D (ψ (N f)) = ψ (N (pderiv i f)) by
    obtain ⟨D,hD⟩ := this
    refine ⟨D, fun m => ?_⟩
    have e : monomial (m - Finsupp.single i 1) (1 * (m i : R)) =
        m i • monomial (m - Finsupp.single i 1) (1 : R) := by
      rw [smul_monomial, nsmul_eq_mul, mul_one, one_mul]
    rw [hD, pderiv_monomial, e, map_nsmul, map_nsmul]
  rcases i with i|i
  · let a := ψ (of R (σ := Fin n) (.inr i))
    refine ⟨LinearMap.mulRight Z a - LinearMap.mulLeft Z a, fun f => ?_⟩
    change _ = ψ (N.toLinearMap _)
    rw [normal_dx N.toLinearMap oN.scalar oN.pos oN.mom, map_sub, map_mul, map_mul]
    rfl
  · let a := ψ (of R (σ := Fin n) (.inl i))
    refine ⟨LinearMap.mulLeft Z a - LinearMap.mulRight Z a, fun f => ?_⟩
    change _ = ψ (N.toLinearMap _)
    rw [normal_dy N.toLinearMap oN.scalar oN.pos oN.mom, map_sub, map_mul, map_mul]
    rfl

end WeylTests

section Generation

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    (p : ℕ) [Fact p.Prime] [CharP R p]

include oN p in
set_option maxHeartbeats 1300000 in
/-- Over any ring of prime characteristic, the image of a Weyl endomorphism
together with the center generates the whole algebra as a module. -/
theorem center_span (ψ : WAlg R n →ₐ[R] WAlg R n)
    (P : WAlg R n → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (ht : ∀ z ∈ Subalgebra.center R (WAlg R n), ∀ b, P (z * ψ b))
    (w : WAlg R n) : P w := by
  classical
  let V := Phase n
  let W := WAlg R n
  let Z := Subalgebra.center R W
  let I := {m : V →₀ ℕ // ∀ i, m i < p}
  have : Finite I := Finite.of_injective
    (fun m : I => (fun i => (⟨m.val i, m.property i⟩ : Fin p))) (by
      intro a b hab
      exact Subtype.ext (DFunLike.ext _ _ fun i => congrArg Fin.val (congrFun hab i)))
  let := Fintype.ofFinite I
  let o : I := ⟨0,fun _ => (Fact.out : p.Prime).pos⟩
  let u (i : I) := N (monomial i.val 1)
  have no : N 1 = 1 := by simpa using oN.scalar 1
  have ho : u o = 1 := by
    change N (monomial 0 1) = _
    exact no
  have tests (φ : W →ₐ[R] W) : ∀ i, ∃ l : W →ₗ[Z] W,
      ∀ j, l (φ (u j)) = if i = j then 1 else 0 := by
    have hh (i : I) : ∃ l : W →ₗ[Z] W, ∀ j : I,
        Finsupp.degree j.val ≤ Finsupp.degree i.val →
        l (φ (u j)) = if i = j then 1 else 0 := by
      obtain ⟨l,hl⟩ := triangular_test (R := R) p (fun m => φ (N (monomial m 1)))
        (by change φ (u o) = 1; rw [ho,map_one])
        (weyl_derivative N oN φ) i.val i.property
      refine ⟨l,fun j h => ?_⟩
      simpa only [Subtype.val_inj] using hl j.val h
    intro i
    obtain ⟨l,hl⟩ := exact_tests (R := R) (fun j => φ (u j)) (fun j => Finsupp.degree j.val)
      hh Finset.univ i (Finset.mem_univ _)
    exact ⟨l,fun j => hl j (Finset.mem_univ _)⟩
  have gen : ∀ x : W, ∃ a : I → Z, ∑ i, a i • u i = x := by
    intro x
    obtain ⟨f,rfl⟩ := N.surjective x
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨a,ea⟩ := hf
      obtain ⟨b,eb⟩ := hg
      exact ⟨a+b, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ea, eb, map_add]⟩
    | monomial m a =>
      obtain ⟨b,c,hbc,hc⟩ := exponent_split p m
      let i : I := ⟨c,hc⟩
      let z : Z := ⟨_, expand_central N oN p (monomial b a)⟩
      refine ⟨fun j => if i = j then z else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp only
        change N (expand p (monomial b a)) * N (monomial c 1) = _
        rw [← normal_expand_mul N oN, expand_monomial, monomial_mul, mul_one, hbc]
      · intro j _ hj
        simp only [if_neg (Ne.symm hj), zero_smul]
      · simp
  obtain ⟨a,ea⟩ := change_basis (R := R) u (fun i => ψ (u i)) o ho gen
    (tests (AlgHom.id R W)) (tests ψ) w
  rw [← ea]
  exact Finset.sum_induction _ P ha hz (fun i _ => ht _ (a i).property (u i))

include oN p in
theorem center_preserved (ψ : WAlg R n →ₐ[R] WAlg R n)
    (z : WAlg R n) (hz : z ∈ Subalgebra.center R (WAlg R n)) :
    ψ z ∈ Subalgebra.center R (WAlg R n) := by
  rw [Subalgebra.mem_center_iff]
  refine center_span N oN p ψ (fun a => a * ψ z = ψ z * a) (by simp) ?_ ?_
  · intro a b ha hb; rw [add_mul, mul_add, ha, hb]
  · intro c hc b
    rw [mul_assoc, ← map_mul, Subalgebra.mem_center_iff.mp hz b, map_mul, ← mul_assoc,
      ← Subalgebra.mem_center_iff.mp hc, mul_assoc]

include oN p in
theorem surj_of_center (ψ : WAlg R n →ₐ[R] WAlg R n)
    (h : ∀ z ∈ Subalgebra.center R (WAlg R n), ∃ a, ψ a = z) :
    Function.Surjective ψ := by
  refine center_span N oN p ψ (fun a => ∃ x, ψ x = a) ⟨0,map_zero ψ⟩ ?_ ?_
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add ψ a b⟩
  · intro c hc b
    obtain ⟨a,rfl⟩ := h c hc
    exact ⟨a*b,map_mul ψ a b⟩

end Generation

section Restricted

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    (p : ℕ) [Fact p.Prime] [CharP R p]
    (ψ : WAlg R n →ₐ[R] WAlg R n)

include oN in
lemma center_polynomials :
    ∃ f : Phase n → Symb n R,
      ∀ i, ψ (of R i) ^ p = N (expand p (f i)) := by
  refine Classical.axiomOfChoice (r := fun i g => ψ (of R i) ^ p = N (expand p g)) ?_
  intro i
  have hc : ψ (of R i) ^ p ∈ Subalgebra.center R (WAlg R n) := by
    rw [← map_pow, ← normal_power N oN, ← expand_X]
    exact center_preserved N oN p ψ _ (expand_central N oN p _)
  obtain ⟨g, hg⟩ := N.surjective (ψ (of R i) ^ p)
  rw [← hg, normal_central N oN] at hc
  obtain ⟨q,hq⟩ := compress p g hc
  exact ⟨q, by rw [hq, hg]⟩

variable (f : Phase n → Symb n R)
    (hf : ∀ i, ψ (of R i) ^ p = N (expand p (f i)))

omit [Fact p.Prime] in
include oN hf in
lemma center_action (g : Symb n R) :
    ψ (N (expand p g)) = N (expand p (aeval f g)) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [expand_C, oN.scalar, AlgHom.commutes, aeval_C, algebraMap_eq, expand_C, oN.scalar]
  | add g g' hg hg' => simp only [map_add, hg, hg']
  | mul_X g i hg =>
    rw [map_mul, normal_expand_mul N oN, map_mul, hg, expand_X,
      normal_power N oN, map_pow, hf, map_mul, aeval_X,
      map_mul, normal_expand_mul N oN]

include oN hf in
lemma weyl_surj_of_poly (hs : Function.Surjective (aeval (R := R) f)) :
    Function.Surjective ψ := by
  apply surj_of_center N oN p
  intro z hz
  obtain ⟨g,rfl⟩ := N.surjective z
  rw [normal_central N oN] at hz
  obtain ⟨q,rfl⟩ := compress p g hz
  obtain ⟨q,rfl⟩ := hs q
  exact ⟨_, center_action N oN p ψ f hf q⟩

include oN hf in
lemma weyl_inj_of_poly (hi : Function.Injective (aeval (R := R) f)) :
    Function.Injective ψ := by
  apply kernel_test N.toLinearMap oN.scalar oN.pos oN.mom
  intro g hd hg
  obtain ⟨q,rfl⟩ := compress p g hd
  change ψ (N (expand p q)) = 0 at hg
  rw [center_action N oN p ψ f hf] at hg
  have hq := N.injective (hg.trans (map_zero N).symm)
  rw [expand_eq_zero (Fact.out : p.Prime).pos] at hq
  rw [hi (hq.trans (map_zero (aeval f)).symm), map_zero]

end Restricted

section Wilson

open Finset
variable {A B : Type} [Ring A] [Ring B]

lemma commutator_pow (x y : A) (h : x * y = y * x + 1) (m : ℕ) :
    x ^ m * y - y * x ^ m = m • x ^ (m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_add, mul_one, ← mul_assoc, ← mul_assoc,
      add_sub_right_comm, ← sub_mul, ih, smul_mul_assoc, Nat.succ_sub_one, succ_nsmul]
    cases m with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, ← pow_succ]

lemma commutator_factorial (x y : A) (h : x * y = y * x + 1) (m : ℕ) :
    ((LinearMap.mulRight ℤ y - LinearMap.mulLeft ℤ y : Module.End ℤ A) ^ m) (x ^ m) =
      (m.factorial : A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, commutator_pow x y h, Nat.succ_sub_one, map_nsmul, ih,
      Nat.factorial_succ, Nat.cast_mul, nsmul_eq_mul]

lemma sum_commutator (x y : A) (m : ℕ) :
    x * y ^ m - y ^ m * x =
      ∑ i ∈ range m, y ^ i * (x * y - y * x) * y ^ (m - 1 - i) := by
  have he := (LinearMap.commute_mulLeft_right (R := ℤ) y y).geom_sum₂_mul m
  have e := congrArg (fun T : Module.End ℤ A => T x) he
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LinearMap.sum_apply] at e
  apply neg_injective
  rw [neg_sub, ← e, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [← neg_mul, ← mul_neg, neg_sub, mul_assoc]

variable (p : ℕ) [Fact p.Prime]

lemma choose_sign (hp : (p : A) = 0) {i : ℕ} (hi : i < p) :
    (-1 : A)^i * ((p-1).choose i : A) = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (p.choose (i+1) : A) = 0 := by
      obtain ⟨a,ha⟩ := (Fact.out : Nat.Prime p).dvd_choose_self (Nat.succ_ne_zero i) hi
      rw [ha, Nat.cast_mul, hp, zero_mul]
    have e : p.choose (i+1) = (p-1).choose i + (p-1).choose (i+1) := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos] using Nat.choose_succ_succ (p-1) i
    rw [e, Nat.cast_add, add_comm] at h
    rw [eq_neg_of_add_eq_zero_left h, pow_succ, mul_neg_one, neg_mul_neg, ih (by omega)]

lemma geometric_operator (x y : A) (h : Commute x y) (hp : (p : A) = 0) :
    (y - x) ^ (p-1) = ∑ i ∈ range p, x ^ i * y ^ (p-1-i) := by
  rw [sub_eq_neg_add, h.neg_left.add_pow, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  refine sum_congr rfl fun i hi => ?_
  rw [neg_pow, mul_assoc, mul_assoc, ← Nat.cast_comm, ← mul_assoc (x^i),
    ← Nat.cast_comm, mul_assoc _ (x^i), ← mul_assoc,
    choose_sign p hp (mem_range.mp hi), one_mul]

lemma sum_factorial [CharP B p] (x y : B) (h : x * y = y * x + 1) :
    (∑ i ∈ range p, y ^ i * x ^ (p-1) * y ^ (p-1-i)) = -1 := by
  have hp : (p : Module.End ℤ B) = 0 := by
    apply LinearMap.ext
    intro b
    rw [Module.End.natCast_apply, nsmul_eq_mul, CharP.cast_eq_zero B p, zero_mul, LinearMap.zero_apply]
  have e := commutator_factorial x y h (p-1)
  rw [geometric_operator p _ _ (LinearMap.commute_mulLeft_right _ _) hp] at e
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.pow_mulLeft, LinearMap.pow_mulRight,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc] at e
  rw [e]
  simpa only [map_natCast, map_neg, map_one] using
    congrArg (ZMod.castHom (dvd_refl p) B) (ZMod.wilsons_lemma p)

lemma divided_generator [CharP B p] (t : A →+* B) (x y : A) (h : x * y = y * x + 1) :
    ∃ a : A, x ^ p * y ^ p - y ^ p * x ^ p = p • a ∧ t a = -1 := by
  refine ⟨∑ i ∈ range p, y ^ i * x ^ (p-1) * y ^ (p-1-i), ?_, ?_⟩
  · rw [sum_commutator]
    simp only [commutator_pow x y h, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  · simp only [map_sum, map_mul, map_pow]
    exact sum_factorial p (t x) (t y) (by rw [← map_mul, h, map_add, map_one, map_mul])

end Wilson

section Divided

variable {A B : Type} [Ring A] [Ring B]

/-- Divide the commutator before reducing the coefficients. -/
def Divided (p : ℕ) (t : A →+* B) (x y : A) (z : B) : Prop :=
  ∃ q, x*y - y*x = p • q ∧ t q = z

variable {p : ℕ} {t : A →+* B} {x x' y y' : A} {z z' : B}

lemma Divided.zero (h : x*y = y*x) : Divided p t x y 0 :=
  ⟨0, by rw [h,sub_self,smul_zero], map_zero _⟩

lemma Divided.swap (h : Divided p t x y z) : Divided p t y x (-z) := by
  obtain ⟨q,hq,eq⟩ := h
  exact ⟨-q,by rw [smul_neg, ← hq,neg_sub],by rw [map_neg,eq]⟩

lemma Divided.add (h : Divided p t x y z) (h' : Divided p t x' y z') :
    Divided p t (x+x') y (z+z') := by
  obtain ⟨q,hq,eq⟩ := h
  obtain ⟨r,hr,er⟩ := h'
  exact ⟨q+r,by rw [smul_add, ← hq, ← hr, add_mul, mul_add]; abel,
    by rw [map_add,eq,er]⟩

lemma Divided.mul (h : Divided p t x y z) (h' : Divided p t x' y z') :
    Divided p t (x*x') y (t x * z' + z * t x') := by
  obtain ⟨q,hq,eq⟩ := h
  obtain ⟨r,hr,er⟩ := h'
  refine ⟨x*r + q*x', ?_, by rw [map_add, map_mul, map_mul, er, eq]⟩
  rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← hr, ← hq]
  noncomm_ring

lemma Divided.unique (h : Divided p t x y z) (h' : Divided p t x y z')
    (hi : Function.Injective (fun a : A => p • a)) : z = z' := by
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := h'
  rw [hi (hq.symm.trans hr)]

lemma Divided.replace_left (h : Divided p t x y z)
    (ker : ∀ a, t a = 0 → ∃ b, a = p • b)
    (he : t x' = t x) (hc : ∀ b, b * t y = t y * b) : Divided p t x' y z := by
  obtain ⟨a,ha⟩ := ker (x'-x) (by rw [map_sub,he,sub_self])
  have hd : Divided p t (x'-x) y 0 := by
    refine ⟨a*y-y*a, ?_, ?_⟩
    · rw [ha, smul_mul_assoc, mul_smul_comm, smul_sub]
    · rw [map_sub, map_mul, map_mul, hc, sub_self]
  simpa only [sub_add_cancel,zero_add] using hd.add h

lemma Divided.replace (h : Divided p t x y z)
    (ker : ∀ a, t a = 0 → ∃ b, a = p • b)
    (hx : t x' = t x) (hy : t y' = t y)
    (cx : ∀ b, b * t x = t x * b) (cy : ∀ b, b * t y = t y * b) :
    Divided p t x' y' z := by
  have cx' : ∀ b, b * t x' = t x' * b := hx.symm ▸ cx
  simpa only [neg_neg] using (((h.replace_left ker hx cy).swap).replace_left ker hy cx').swap

lemma Divided.map {φ : A →+* A} {ψ : B →+* B} (h : Divided p t x y z)
    (he : ∀ a, ψ (t a) = t (φ a)) : Divided p t (φ x) (φ y) (ψ z) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨φ q, by rw [← map_mul, ← map_mul, ← map_sub, hq, map_nsmul], (he _).symm⟩

end Divided

section Leibniz

variable {σ R : Type} [Fintype σ] [CommRing R]

lemma poisson_add (f g h : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (f+g) h = poissonBracket f h + poissonBracket g h := by
  rw [poissonBracket, poissonBracket, poissonBracket, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_add,map_add]; ring

lemma poisson_product (f g h : MvPolynomial (σ ⊕ σ) R) :
    poissonBracket (f*g) h = f * poissonBracket g h + poissonBracket f h * g := by
  rw [poissonBracket, poissonBracket, poissonBracket, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [pderiv_mul,pderiv_mul]; ring

end Leibniz

section Bracket

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    {B : Type} [Ring B] (p : ℕ) (t : WAlg R n →+* B)
    (Z : Symb n R →+* B)
    (hZ : ∀ g, t (N (expand p g)) = Z g)

include oN hZ in
lemma bracket_extend (g : Symb n R)
    (hg : ∀ i, Divided p t (N (expand p (X i))) (N (expand p g)) (-Z (poissonBracket (X i) g)))
    (f : Symb n R) :
    Divided p t (N (expand p f)) (N (expand p g)) (-Z (poissonBracket f g)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hz : poissonBracket (C a) g = 0 := by simp [poissonBracket]
    rw [expand_C, oN.scalar, hz, map_zero, neg_zero]
    exact Divided.zero (Algebra.commutes _ _)
  | add a b ha hb =>
    rw [map_add, map_add, poisson_add, map_add, neg_add]
    exact ha.add hb
  | mul_X a i ha =>
    have hi := hg i
    rcases i with i|i
    · have h := hi.mul ha
      rw [hZ, hZ, expand_X, normal_power N oN, mul_neg, neg_mul, ← neg_add] at h
      rw [map_mul, expand_X, normal_xpow N oN, mul_comm a, poisson_product, map_add,
        map_mul, map_mul]
      exact h
    · have h := ha.mul hi
      rw [hZ, hZ, expand_X, normal_power N oN, mul_neg, neg_mul, ← neg_add] at h
      rw [map_mul, expand_X, normal_ypow N oN, poisson_product, map_add, map_mul, map_mul]
      exact h

include oN hZ in
lemma bracket_formula [Fact p.Prime] [CharP B p] (f g : Symb n R) :
    Divided p t (N (expand p f)) (N (expand p g)) (-Z (poissonBracket f g)) := by
  apply bracket_extend N oN p t Z hZ g
  intro i
  suffices hh : Divided p t (N (expand p g)) (N (expand p (X i)))
      (-Z (poissonBracket g (X i))) by
    rw [poissonBracket_swap, map_neg, neg_neg] at hh
    exact hh.swap
  apply bracket_extend N oN p t Z hZ (X i)
  intro j
  rw [expand_X, expand_X, normal_power N oN, normal_power N oN]
  rcases j with j|j <;> rcases i with i|i
  · rw [poissonBracket_X_inl_inl, map_zero, neg_zero]
    exact Divided.zero ((show Commute _ _ from of_inl_mul_comm R j i).pow_pow p p)
  · rw [poissonBracket_X_inl_inr]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl, map_one]
      exact divided_generator p t _ _ (of_inl_mul_of_inr_self R i)
    rw [if_neg h, map_zero, neg_zero]
    exact Divided.zero ((show Commute _ _ from of_inl_mul_of_inr_of_ne R h).pow_pow p p)
  · rw [poissonBracket_X_inr_inl]
    by_cases h : j = i
    · subst j
      rw [if_pos rfl, map_neg, map_one]
      have h' : Divided p t (of R (σ := Fin n) (.inl i) ^ p)
          (of R (.inr i) ^ p) (-1) := divided_generator p t _ _ (of_inl_mul_of_inr_self R i)
      exact h'.swap
    rw [if_neg h, map_zero, neg_zero]
    exact Divided.zero ((show Commute _ _ from of_inl_mul_of_inr_of_ne R (Ne.symm h)).symm.pow_pow p p)
  · rw [poissonBracket_X_inr_inr, map_zero, neg_zero]
    exact Divided.zero ((show Commute _ _ from of_inr_mul_comm R j i).pow_pow p p)

end Bracket

section Compactness

variable {σ : Type} {K : ℕ → Type} [∀ i, Field (K i)]

/-- Quotient the product of the fields by equality almost everywhere. -/
lemma limit_field (p : ℕ → ℕ) [∀ i, CharP (K i) (p i)] (hp : ∀ i, i < p i) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (q : (∀ i, K i) →+* L),
      Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∀ᶠ i in hyperfilter ℕ, x i = 0 := by
  let I : Ideal (∀ i, K i) :=
    { carrier := {x | ∀ᶠ i in hyperfilter ℕ, x i = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro a b ha hb
        exact (ha.and hb).mono fun i h => by change a i + b i = 0; rw [h.1, h.2, zero_add]
      smul_mem' := by
        intro a b hb
        exact hb.mono fun i h => by change a i * b i = 0; rw [h, mul_zero] }
  have : I.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
    · intro h
      obtain ⟨i, hi⟩ := (show ∀ᶠ i in hyperfilter ℕ, (1 : K i) = 0 from h).exists
      exact one_ne_zero hi
    · intro J x hIJ hx hxJ
      have hn : ∀ᶠ i in hyperfilter ℕ, x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
      have h : 1 - x⁻¹ * x ∈ J := hIJ (show 1 - x⁻¹ * x ∈ I from
        hn.mono fun i hi => by change 1 - (x i)⁻¹ * x i = 0; rw [inv_mul_cancel₀ hi, sub_self])
      simpa only [sub_add_cancel] using J.add_mem h (J.mul_mem_left x⁻¹ hxJ)
  let := Ideal.Quotient.field I
  have : CharZero ((∀ i, K i) ⧸ I) := by
    apply charZero_of_inj_zero
    intro m hm
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at hm
    have hu : ∀ᶠ i in hyperfilter ℕ, (m : K i) = 0 := by
      change ∀ᶠ i in hyperfilter ℕ, (m : ∀ i, K i) i = 0 at hm
      simpa using hm
    obtain ⟨i, hi, hmi⟩ := (hu.and ((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff (K i) (p i) m).mp hi)
      (lt_of_le_of_lt hmi (hp i))
  exact ⟨_, inferInstance, inferInstance, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

/-- Bounded degree makes it possible to assemble the coefficients into a single polynomial. -/
lemma assemble [Finite σ] (d : ℕ) (f : ∀ i, MvPolynomial σ (K i))
    (hf : ∀ i, (f i).totalDegree ≤ d) :
    ∃ F : MvPolynomial σ (∀ i, K i), ∀ i, MvPolynomial.map (Pi.evalRingHom K i) F = f i := by
  classical
  let s := (Finsupp.finite_of_degree_le (σ := σ) d).toFinset
  refine ⟨∑ m ∈ s, monomial m (fun i => coeff m (f i)), fun i => ?_⟩
  rw [map_sum]
  simp only [map_monomial, Pi.evalRingHom_apply]
  conv_rhs => rw [(f i).as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    exact (Finsupp.finite_of_degree_le (σ := σ) d).mem_toFinset.mpr
      ((le_totalDegree hm).trans (hf i))
  · intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero]

lemma map_bracket {R S : Type} [CommRing R] [CommRing S] [Fintype σ] (q : R →+* S)
    (f g : MvPolynomial (σ ⊕ σ) R) :
    MvPolynomial.map q (poissonBracket f g) =
      poissonBracket (MvPolynomial.map q f) (MvPolynomial.map q g) := by
  simp only [poissonBracket, map_sum, map_sub, map_mul, pderiv_map]

lemma map_substitution {R S : Type} [CommRing R] [CommRing S] (q : R →+* S)
    (f : σ → MvPolynomial σ R) (g : MvPolynomial σ R) :
    MvPolynomial.map q (aeval f g) = aeval (MvPolynomial.map q ∘ f) (MvPolynomial.map q g) :=
  map_eval₂ q f g

lemma specialize_eq {L : Type} [Field L] (q : (∀ i, K i) →+* L)
    (hq : ∀ x, q x = 0 ↔ ∀ᶠ i in hyperfilter ℕ, x i = 0)
    (f g : MvPolynomial σ (∀ i, K i)) (h : MvPolynomial.map q f = MvPolynomial.map q g) :
    ∀ᶠ i in hyperfilter ℕ, MvPolynomial.map (Pi.evalRingHom K i) f =
      MvPolynomial.map (Pi.evalRingHom K i) g := by
  have hm : MvPolynomial.map q (f - g) = 0 := by rw [map_sub, h, sub_self]
  have hc : ∀ᶠ i in hyperfilter ℕ, ∀ m ∈ (f - g).support, coeff m (f - g) i = 0 := by
    refine (eventually_all_finset _).mpr fun m _ => (hq _).mp ?_
    rw [← coeff_map, hm, coeff_zero]
  filter_upwards [hc] with i hi
  rw [← sub_eq_zero, ← map_sub]
  ext m
  rw [coeff_map, coeff_zero]
  by_cases hmem : m ∈ (f - g).support
  · exact hi m hmem
  · rw [notMem_support_iff.mp hmem, map_zero]

/-- A substitution identity on the variables already gives a left inverse. -/
lemma subst_inverse {R : Type} [CommRing R] (f g : σ → MvPolynomial σ R)
    (h : ∀ j, aeval f (g j) = X j) :
    Function.LeftInverse (aeval (R := R) f) (aeval (R := R) g) := by
  intro a
  rw [comp_aeval_apply, funext h, aeval_X_left_apply]

set_option maxHeartbeats 950000 in
/-- Both inverse identities can be tested on finitely many generators and transferred
at once. This gives an actual two-sided inverse with a uniform degree bound. -/
theorem uniform_poisson {n : ℕ}
    (h : ∀ (L : Type) [Field L] [CharZero L], PoissonConjectureFor L n) (d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (p : ℕ) [CharP k p], B < p →
      ∀ f : Phase n → Symb n k,
      (∀ v, (f v).totalDegree ≤ d) →
      (∀ v w, poissonBracket (f v) (f w) = poissonBracket (X v) (X w)) →
      ∃ g : Phase n → Symb n k,
        ∀ j, (g j).totalDegree ≤ B ∧ aeval f (g j) = X j ∧ aeval g (f j) = X j := by
  classical
  by_contra! hbad
  choose K kf p kp hp f hd hbr bad using hbad
  obtain ⟨L, lF, lC, q, surj, zero⟩ := limit_field (K := K) p hp
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice <| fun j : Phase n => assemble (K := K) d (fun i => f i j) (fun i => hd i j)
  have hP : IsPoissonEndomorphism (aeval (MvPolynomial.map q ∘ F)) := by
    intro a b
    rw [aeval_X, aeval_X, Function.comp_apply, Function.comp_apply, ← map_bracket]
    have hb : poissonBracket (F a) (F b) = poissonBracket (X a) (X b) := by
      have hh (i : ℕ) : MvPolynomial.map (Pi.evalRingHom K i) (poissonBracket (F a) (F b)) =
          MvPolynomial.map (Pi.evalRingHom K i) (poissonBracket (X a) (X b)) := by
        rw [map_bracket, map_bracket, map_X, map_X, hF, hF, hbr]
      apply MvPolynomial.ext
      intro m
      funext i
      have e := congrArg (coeff m) (hh i)
      rw [coeff_map, coeff_map] at e
      exact e
    rw [hb, map_bracket, map_X, map_X]
  obtain ⟨inj, sur⟩ := h L _ hP
  let A := MvPolynomial.map q ∘ F
  choose G hG using fun j : Phase n => sur (X j)
  choose P hP' using fun j : Phase n => MvPolynomial.map_surjective q surj (G j)
  have back (j) : aeval G (A j) = X j := by
    apply inj
    exact (subst_inverse A G hG (A j)).trans (aeval_X A j).symm
  have transfer (u v : Phase n → Symb n (∀ i, K i))
      (e : ∀ j, aeval (MvPolynomial.map q ∘ u) (MvPolynomial.map q (v j)) = X j) :
      ∀ᶠ i in hyperfilter ℕ, ∀ j, aeval (MvPolynomial.map (Pi.evalRingHom K i) ∘ u)
        (MvPolynomial.map (Pi.evalRingHom K i) (v j)) = X j := by
    refine eventually_all.mpr fun j => ?_
    have eq := specialize_eq (K := K) q zero (aeval u (v j)) (X j)
      (by rw [map_substitution, e, map_X])
    simpa only [map_substitution, map_X] using eq
  have eq : MvPolynomial.map q ∘ P = G := funext hP'
  have h₁ := transfer F P (fun j => by rw [hP', hG])
  have h₂ := transfer P F (fun j => by rw [eq]; exact back j)
  let D := Finset.univ.sup fun j => (P j).totalDegree
  obtain ⟨i,hi,hi',hDi⟩ := (h₁.and (h₂.and
    ((eventually_ge_atTop D).filter_mono Nat.hyperfilter_le_atTop))).exists
  let ρ := Pi.evalRingHom K i
  have hfi : MvPolynomial.map ρ ∘ F = f i := funext fun a => hF a i
  obtain ⟨j,hj⟩ := bad i (MvPolynomial.map ρ ∘ P)
  have hdj : (MvPolynomial.map ρ (P j)).totalDegree ≤ i :=
    le_trans (Finset.sup_mono (support_map_subset ρ (P j)))
      ((Finset.le_sup (f := fun j => (P j).totalDegree) (Finset.mem_univ j)).trans hDi)
  refine hj hdj ?_ ?_
  · rw [← hfi]; exact hi j
  · rw [← hfi]; exact hi' j

end Compactness

section ModP

variable {n : ℕ} {R : Type} [CommRing R]
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (oN : OrderingRules N)
    {S : Type} [CommRing S]
    (M : Symb n S ≃ₗ[S] WAlg S n)
    (oM : OrderingRules M)
    (p : ℕ) [Fact p.Prime] [CharP S p]
    (r : R →+* S) (t : WAlg R n →+* WAlg S n)
    (tc : ∀ a, t (algebraMap R _ a) = algebraMap S _ (r a))
    (tv : ∀ i, t (of R i) = of S i)

omit [Fact p.Prime] in
include N in
lemma torsion_free [IsDomain R] [CharZero R] (hp : p ≠ 0) :
    Function.Injective (fun w : WAlg R n => p • w) := by
  intro a b h
  apply N.symm.injective
  change p • a = p • b at h
  have he := congrArg N.symm h
  rw [map_nsmul, map_nsmul] at he
  ext m
  have hc := congrArg (coeff m) he
  rw [coeff_smul, coeff_smul, nsmul_eq_mul, nsmul_eq_mul] at hc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp) hc

omit [Fact p.Prime] [CharP S p] in
include oN oM tc tv in
lemma kernel_p (hk : ∀ a, r a = 0 ↔ (p : R) ∣ a)
    (x) (hx0 : t x = 0) : ∃ y, x = p • y := by
  obtain ⟨f,rfl⟩ := N.surjective x
  rw [normal_map N M oN oM r t tc tv] at hx0
  have hz := M.injective (hx0.trans (map_zero M).symm)
  obtain ⟨g,eg⟩ := (C_dvd_iff_map_hom_eq_zero r (p : R) hk f).mpr hz
  exact ⟨N g, by rw [eg, ← smul_eq_C_mul, Nat.cast_smul_eq_nsmul, map_nsmul]⟩

omit [Fact p.Prime] in
include oM in
lemma weyl_char : CharP (WAlg S n) p := by
  apply charP_of_injective_algebraMap (R := S)
  intro a b h
  rw [← oM.scalar, ← oM.scalar] at h
  simpa only [coeff_zero_C] using congrArg (coeff 0) (M.injective h)

omit [Fact p.Prime] in
include oN oM tc tv in
lemma center_lift :
    ∃ Z : Symb n R →+* WAlg S n,
      (∀ g, t (N (expand p g)) = Z g) ∧
      (∀ g, Z g = M (expand p (MvPolynomial.map r g))) := by
  have he (f) : t (N (expand p f)) = M (expand p (MvPolynomial.map r f)) := by
    rw [normal_map N M oN oM r t tc tv, map_expand]
  let Z : Symb n R →+* WAlg S n :=
    { toFun := fun g => M (expand p (MvPolynomial.map r g))
      map_zero' := by rw [map_zero,map_zero,map_zero]
      map_add' := by intros; simp only [map_add]
      map_one' := by rw [map_one,map_one]; simpa using oM.scalar 1
      map_mul' := by
        intro a b
        rw [map_mul, map_mul, normal_expand_mul M oM] }
  exact ⟨Z,he,fun _ => rfl⟩

lemma fixed_constants {A : Type} [Ring A]
    (Z : Symb n R →+* A)
    (φ : A →+* A) (v w : Phase n) :
    φ (Z (poissonBracket (X v) (X w))) = Z (poissonBracket (X v) (X w)) := by
  rcases v with v|v <;> rcases w with w|w <;> by_cases h : v = w <;> simp [h]

include oN oM tc tv in
set_option maxHeartbeats 850000 in
/-- Reduction modulo p of a lifted Weyl endomorphism preserves the symplectic bracket
on the polynomial center. No smoothness assumption on the coefficient ring is needed. -/
theorem poisson_mod_p [IsDomain R] [CharZero R]
    (hk : ∀ a, r a = 0 ↔ (p : R) ∣ a) (hr : Function.Surjective r)
    (φ : WAlg R n →ₐ[R] WAlg R n)
    (ψ : WAlg S n →ₐ[S] WAlg S n)
    (nat : ∀ a, ψ (t a) = t (φ a))
    (f : Phase n → Symb n S)
    (hf : ∀ i, ψ (of S i) ^ p = M (expand p (f i))) (v w) :
    poissonBracket (f v) (f w) = poissonBracket (X v) (X w) := by
  have := weyl_char M oM p
  obtain ⟨Z,hZ,eZ⟩ := center_lift N oN M oM p r t tc tv
  have form := bracket_formula N oN p t Z hZ
  obtain ⟨F,hF⟩ := Classical.axiomOfChoice fun i => MvPolynomial.map_surjective r hr (f i)
  have he (i) : t (φ (N (expand p (X i)))) = t (N (expand p (F i))) := by
    rw [← nat, hZ, hZ, eZ, eZ, hF, map_X, expand_X, normal_power M oM, map_pow, hf]
  have hc (i) (b) : b * t (N (expand p (F i))) = t (N (expand p (F i))) * b := by
    rw [hZ, eZ]
    exact Subalgebra.mem_center_iff.mp (expand_central M oM p _) b
  have hh := (form (F v) (F w)).replace
    (kernel_p N oN M oM p r t tc tv hk) (he v) (he w) (hc v) (hc w)
  have h' := (form (X v) (X w)).map (φ := φ.toRingHom) (ψ := ψ.toRingHom) nat
  have eq := hh.unique h' (torsion_free N p (Fact.out : p.Prime).ne_zero)
  rw [map_neg, fixed_constants, neg_inj, eZ, eZ, map_bracket, map_bracket, map_X, map_X, hF, hF] at eq
  exact expand_injective (Fact.out : p.Prime).pos (M.injective eq)

end ModP

section Specialization

variable {L : Type} [Field L]

lemma integers_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases h : I = ⊥
  · subst I
    refine le_bot_iff.mp fun x hx => ?_
    have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · have := hI.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma residue_prime (k : Type) [Field k] [Algebra.FiniteType ℤ k] : (ringChar k).Prime := by
  refine (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right fun he => ?_
  have : CharP k 0 := ringChar.of_eq he
  have := CharP.charP_to_charZero k
  have := integers_jacobson
  have := finite_of_finite_type_of_isJacobsonRing ℤ k
  exact Int.not_isField (isField_of_isIntegral_of_isField (algebraMap ℤ k).injective_int
    (Field.toIsField k))

/-- Invert B! to force every closed point to have characteristic greater than B. -/
lemma large_residue_field [CharZero L] (s : Finset L) (B : ℕ) :
    ∃ S : Subalgebra ℤ L, (∀ a ∈ s, a ∈ S) ∧
      ∃ (k : Type) (_ : Field k) (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p)
        (ρ : S →+* k), B < p ∧ Function.Surjective ρ := by
  classical
  let t := insert (B.factorial : L)⁻¹ s
  let S := Algebra.adjoin ℤ (t : Set L)
  have : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset t)
  refine ⟨S, fun a ha => Algebra.subset_adjoin (Finset.mem_insert_of_mem ha), ?_⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field I
  let k := S ⧸ I
  let ρ := Ideal.Quotient.mk I
  have hp := @residue_prime k (Ideal.Quotient.field I) (Algebra.FiniteType.of_surjective
    (ρ.toIntAlgHom) (show Function.Surjective ρ from Ideal.Quotient.mk_surjective))
  refine ⟨k, inferInstance, ringChar k, ⟨hp⟩, ringChar.charP k, ρ, ?_, Ideal.Quotient.mk_surjective⟩
  by_contra! hle
  have h0 : (B.factorial : k) = 0 :=
    (ringChar.spec k _).mpr (Nat.dvd_factorial hp.pos hle)
  let a : S := ⟨_, Algebra.subset_adjoin (show (B.factorial : L)⁻¹ ∈ (t : Set L)
    from Finset.mem_insert_self _ _)⟩
  have e : (B.factorial : S) * a = 1 := by
    apply Subtype.ext
    change (B.factorial : L) * (B.factorial : L)⁻¹ = 1
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B))
  have ee := congrArg ρ e
  rw [map_mul, map_one, map_natCast, h0, zero_mul] at ee
  exact zero_ne_one ee

lemma separate {V : Type} [AddCommGroup V] [Module L V] (U : Submodule L V) {x : V}
    (hx : x ∉ U) : ∃ ℓ : V →ₗ[L] L, ℓ x = 1 ∧ ∀ y ∈ U, ℓ y = 0 := by
  have hx' : U.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero U).mp hx
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one L hx'
  refine ⟨g.comp U.mkQ, hg, ?_⟩
  intro y hy
  have he : U.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hy
  rw [LinearMap.comp_apply, he, map_zero]

variable {σ : Type}

/-- A finite family of linear constraints only uses finitely many values of the dual vector. -/
lemma finite_dual (ℓ : MvPolynomial σ L →ₗ[L] L) (s : Finset (MvPolynomial σ L)) :
    ∃ w : (σ →₀ ℕ) → L, (Set.range w).Finite ∧
      ∀ f ∈ s, ℓ f = ∑ m ∈ f.support, coeff m f * w m := by
  classical
  let t := s.biUnion support
  let w (m : σ →₀ ℕ) := if m ∈ t then ℓ (monomial m 1) else 0
  refine ⟨w, ?_, fun f hf => ?_⟩
  · apply (t.finite_toSet.image (fun m => ℓ (monomial m 1)) |>.insert 0).subset
    rintro _ ⟨m,rfl⟩
    by_cases h : m ∈ t
    · exact Or.inr ⟨m, h, (if_pos h).symm⟩
    · exact Or.inl (if_neg h)
  · conv_lhs => rw [f.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have ht : m ∈ t := Finset.mem_biUnion.mpr ⟨f, hf, hm⟩
    have he : monomial m (coeff m f) = coeff m f • monomial m (1 : L) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [he, map_smul, smul_eq_mul, show w m = _ from if_pos ht]

/-- Weighted coefficient sums commute with extension and reduction of the coefficients. -/
lemma weight_map {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (w : (σ →₀ ℕ) → R) (f : MvPolynomial σ R) :
    ρ (∑ m ∈ f.support, coeff m f * w m) =
      ∑ m ∈ (MvPolynomial.map ρ f).support, coeff m (MvPolynomial.map ρ f) * ρ (w m) := by
  rw [map_sum]
  simp_rw [map_mul, ← coeff_map]
  symm
  exact Finset.sum_subset (support_map_subset ρ f) fun m _ hm => by
    rw [notMem_support_iff.mp hm, zero_mul]

end Specialization

section Descent

variable {σ L : Type} [Field L]

lemma weighted_coefficients (w : (σ →₀ ℕ) → L) :
    ∃ ℓ : MvPolynomial σ L →ₗ[L] L, ∀ f, ℓ f = ∑ m ∈ f.support, coeff m f * w m := by
  refine ⟨(basisMonomials σ L).constr L w, fun f => ?_⟩
  rw [Module.Basis.constr_apply]
  rfl

lemma annihilates_bounded (B : ℕ) (ℓ : MvPolynomial σ L →ₗ[L] L)
    (h : ∀ m, Finsupp.degree m ≤ B → ℓ (monomial m 1) = 0)
    (g : MvPolynomial σ L) (hg : g.totalDegree ≤ B) : ℓ g = 0 := by
  conv_lhs => rw [g.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have he : monomial m (coeff m g) = coeff m g • monomial m (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, h m ((le_totalDegree hm).trans hg), smul_zero]

set_option maxHeartbeats 600000 in
/-- A separating functional gives a finite certificate against a bounded preimage,
valid under every specialization of a sufficiently large coefficient subring. -/
lemma obstruction [Finite σ] (B : ℕ)
    (T : MvPolynomial σ L →ₗ[L] MvPolynomial σ L) (v : σ)
    (hv : X v ∉ LinearMap.range T) :
    ∃ s : Finset L, ∀ (S : Subalgebra ℤ L), (∀ a ∈ s, a ∈ S) →
      ∀ (k : Type) [Field k] (ρ : S →+* k)
        (U : MvPolynomial σ S → MvPolynomial σ S)
        (V : MvPolynomial σ k →ₗ[k] MvPolynomial σ k),
        (∀ g, MvPolynomial.map S.val.toRingHom (U g) =
          T (MvPolynomial.map S.val.toRingHom g)) →
        (∀ g, MvPolynomial.map ρ (U g) = V (MvPolynomial.map ρ g)) →
        ∀ g, g.totalDegree ≤ B → V g ≠ X v := by
  classical
  obtain ⟨ℓ, hℓ, hT⟩ := separate _ hv
  let t := (Finsupp.finite_of_degree_le (σ := σ) B).toFinset
  let D := insert (X v) (t.image (fun m => T (monomial m 1)))
  obtain ⟨w, hw, hwℓ⟩ := finite_dual ℓ D
  refine ⟨hw.toFinset, ?_⟩
  intro S hs k _ ρ U V hU hV g hg he
  let ι := S.val.toRingHom
  let W (m) : S := ⟨w m, hs _ (hw.mem_toFinset.mpr (Set.mem_range_self m))⟩
  obtain ⟨l,hl⟩ := weighted_coefficients (fun m => ρ (W m))
  have transfer (f : MvPolynomial σ S) (hf : MvPolynomial.map ι f ∈ D)
      (a : S) (ha : ℓ (MvPolynomial.map ι f) = ι a) :
      l (MvPolynomial.map ρ f) = ρ a := by
    rw [hl, ← weight_map]
    apply congrArg ρ
    apply (show Function.Injective ι from Subtype.val_injective)
    rw [weight_map, ← ha, hwℓ _ hf]
    rfl
  have one : l (X v) = 1 := by
    have hu := transfer (X v) (by rw [map_X]; exact Finset.mem_insert_self _ _) 1
      (by rw [map_X, hℓ, map_one])
    rwa [map_X, map_one] at hu
  have hz : (l.comp V) g = 0 := by
    apply annihilates_bounded B _ _ g hg
    intro m hm
    have mem : m ∈ t := (Finsupp.finite_of_degree_le (σ := σ) B).mem_toFinset.mpr hm
    have em : MvPolynomial.map ι (U (monomial m 1)) = T (monomial m 1) := by
      rw [hU, map_monomial, map_one]
    have hD : MvPolynomial.map ι (U (monomial m 1)) ∈ D := by
      rw [em]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem)
    have hu := transfer _ hD 0 (by rw [em, map_zero]; exact hT _ ⟨_,rfl⟩)
    rw [hV, map_monomial, map_one, map_zero] at hu
    exact hu
  rw [LinearMap.comp_apply, he, one] at hz
  exact one_ne_zero hz

end Descent

section Bridge

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

lemma transport_symbols
    (N : Symb n R ≃ₗ[R] WAlg R n)
    (M : Symb n S ≃ₗ[S] WAlg S n)
    (r : R →+* S) (t : WAlg R n →+* WAlg S n)
    (ht : ∀ g, t (N g) = M (MvPolynomial.map r g))
    (φ : WAlg R n →ₐ[R] WAlg R n)
    (ψ : WAlg S n →ₐ[S] WAlg S n)
    (he : ∀ x, t (φ x) = ψ (t x)) (g : Symb n R) :
    MvPolynomial.map r (N.symm (φ (N g))) = M.symm (ψ (M (MvPolynomial.map r g))) := by
  apply M.injective
  rw [← ht, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, he, ht]

lemma onto_of_generators (φ : WAlg R n →ₐ[R] WAlg R n)
    (h : ∀ i, ∃ x, φ x = of R i) : Function.Surjective φ := by
  refine word_induction (fun a => ∃ x, φ x = a) (fun a => ⟨_, φ.commutes a⟩) ?_ ?_ ?_
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a + b, map_add φ _ _⟩
  · rintro r _ ⟨a,rfl⟩
    exact ⟨r • a, map_smul φ _ _⟩
  · rintro i _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := h i
    exact ⟨b * a, by rw [map_mul,hb]⟩

set_option maxHeartbeats 1500000 in
/-- Uniform bounded inversion for liftable prime characteristic maps implies surjectivity
in characteristic zero. Only finitely many coefficients are specialized at a time. -/
theorem descent (n : ℕ)
    (bound : ∀ d : ℕ, ∃ B : ℕ, ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A]
      (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], B < p →
      ∀ (ρ : A →+* k) (t : WAlg A n →+* WAlg k n),
        (∀ a, t (algebraMap A _ a) = algebraMap k _ (ρ a)) →
        (∀ i, t (of A i) = of k i) →
      ∀ (φ : WAlg A n →ₐ[A] WAlg A n)
        (ψ : WAlg k n →ₐ[k] WAlg k n),
        (∀ x, ψ (t x) = t (φ x)) →
      ∀ N : Symb n k ≃ₗ[k] WAlg k n,
        OrderingRules N →
        (∀ i, (N.symm (ψ (of k i))).totalDegree ≤ d) →
        ∀ v, ∃ g : Symb n k, g.totalDegree ≤ B ∧ ψ (N g) = of k v)
    (L : Type) [Field L] [CharZero L] : DixmierConjectureFor L n := by
  classical
  intro φ
  obtain ⟨N,oN⟩ := pbw L n
  refine ⟨kernel_test N.toLinearMap oN.scalar oN.pos oN.mom φ ?_, onto_of_generators φ ?_⟩
  · intro f hd hf
    change φ (N f) = 0 at hf
    rw [constant_of_deriv_zero f hd, oN.scalar, AlgHom.commutes, ← oN.scalar] at hf
    exact (constant_of_deriv_zero f hd).trans (N.injective (hf.trans (map_zero N).symm))
  intro v
  let T := N.symm.toLinearMap.comp (φ.toLinearMap.comp N.toLinearMap)
  suffices X v ∈ LinearMap.range T by
    obtain ⟨f, hf⟩ := this
    change N.symm (φ (N f)) = X v at hf
    exact ⟨N f, by rw [← N.apply_symm_apply (φ (N f)), hf, normal_X N oN]⟩
  by_contra hv
  let F (i) := N.symm (φ (of L i))
  let d := Finset.univ.sup fun i => (F i).totalDegree
  obtain ⟨B,hB⟩ := bound d
  obtain ⟨s,hs⟩ := obstruction B T v hv
  let c := Finset.univ.biUnion fun i => (F i).coeffs
  obtain ⟨A,hA,k,kf,p,pp,cp,ρ,hp,_⟩ := large_residue_field (s ∪ c) B
  let ι := A.val.toRingHom
  have hi : Function.Injective ι := Subtype.val_injective
  have hF (i) : F i ∈ Set.range (MvPolynomial.map ι) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact ⟨⟨a,hA _ (Finset.mem_union_right s (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, ha⟩))⟩, rfl⟩
  obtain ⟨G,hG⟩ := Classical.axiomOfChoice hF
  obtain ⟨M,ordM⟩ := pbw A n
  obtain ⟨u,uc,uv⟩ := weyl_map ι n
  have hu := normal_map M N ordM oN ι u uc uv
  have ui : Function.Injective u := by
    intro a b hab
    obtain ⟨a,rfl⟩ := M.surjective a
    obtain ⟨b,rfl⟩ := M.surjective b
    rw [hu, hu] at hab
    rw [MvPolynomial.map_injective ι hi (N.injective hab)]
  have ha (i) : u (M (G i)) = φ (of L i) := by
    rw [hu, hG]
    exact N.apply_symm_apply _
  obtain ⟨Φ, hΦ, eΦ⟩ := descend_weyl u ui ι uc uv φ (fun i => M (G i)) ha
  obtain ⟨Q,ordQ⟩ := pbw k n
  obtain ⟨t,tc,tv⟩ := weyl_map ρ n
  have ht := normal_map M Q ordM ordQ ρ t tc tv
  obtain ⟨ψ,eψ⟩ := extend_weyl ρ t tc tv Φ
  have hd (i) : (Q.symm (ψ (of k i))).totalDegree ≤ d := by
    rw [← tv, eψ, hΦ, ht, LinearEquiv.symm_apply_apply]
    have eq : (G i).support = (F i).support := by
      rw [← hG, support_map_of_injective _ hi]
    have hdeg : (F i).totalDegree ≤ d :=
      Finset.le_sup (f := fun i => (F i).totalDegree) (Finset.mem_univ i)
    exact le_trans (Finset.sup_mono ((support_map_subset ρ (G i)).trans eq.le)) hdeg
  obtain ⟨g,hg,eg⟩ := hB A k p hp ρ t tc tv Φ ψ eψ Q ordQ hd v
  let V := Q.symm.toLinearMap.comp (ψ.toLinearMap.comp Q.toLinearMap)
  apply hs A (fun a ha => hA a (Finset.mem_union_left _ ha)) k ρ
    (fun f => M.symm (Φ (M f))) V (transport_symbols M N ι u hu Φ φ eΦ)
    (transport_symbols M Q ρ t ht Φ ψ (fun x => (eψ x).symm)) g hg
  change Q.symm (ψ (Q g)) = X v
  rw [eg, ← normal_X Q ordQ, LinearEquiv.symm_apply_apply]

end Bridge

section Finish

variable {n : ℕ} {k : Type} [Field k]
    (N : Symb n k ≃ₗ[k] WAlg k n)
    (oN : OrderingRules N)
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (ψ : WAlg k n →ₐ[k] WAlg k n)
    (f : Phase n → Symb n k)
    (hf : ∀ i, ψ (of k i) ^ p = N (expand p (f i)))

omit [CharP k p] in
include oN hf in
lemma center_degree (i) : (f i).totalDegree = (N.symm (ψ (of k i))).totalDegree := by
  apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
  rw [← totalDegree_expand, ← power_degree N oN, hf, LinearEquiv.symm_apply_apply]

include oN hf in
lemma lift_inverse (B : ℕ)
    (hB : ∃ g : Phase n → Symb n k,
      ∀ j, (g j).totalDegree ≤ B ∧ aeval f (g j) = X j ∧ aeval g (f j) = X j)
    (i) : ∃ g : Symb n k, g.totalDegree ≤ B ∧ ψ (N g) = of k i := by
  obtain ⟨G,hG⟩ := hB
  have hs := (subst_inverse f G fun j => (hG j).2.1).surjective
  have hi := weyl_inj_of_poly N oN p ψ f hf (subst_inverse G f fun j => (hG j).2.2).injective
  obtain ⟨a,ha⟩ := weyl_surj_of_poly N oN p ψ f hf hs (of k i)
  obtain ⟨hg,eg,_⟩ := hG i
  have e : a ^ p = N (expand p (G i)) := by
    apply hi
    rw [map_pow, ha, center_action N oN p ψ f hf, eg, expand_X, normal_power N oN]
  refine ⟨N.symm a, ?_, by rw [N.apply_symm_apply, ha]⟩
  have ed : (N.symm a).totalDegree = (G i).totalDegree := by
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    rw [← power_degree N oN, e, LinearEquiv.symm_apply_apply, totalDegree_expand]
  exact ed.trans_le hg

end Finish

lemma factor_mod_p {R k : Type} [CommRing R] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (ρ : R →+* k) :
    ∃ (S : Type) (_ : CommRing S) (_ : CharP S p) (r : R →+* S) (s : S →+* k),
      Function.Surjective r ∧ (∀ a, r a = 0 ↔ (p : R) ∣ a) ∧ ∀ a, s (r a) = ρ a := by
  let I := Ideal.span ({(p : R)} : Set R)
  have he : ρ p = 0 := by rw [map_natCast,CharP.cast_eq_zero k p]
  have hn : (p : R) ∈ nonunits R := fun h => (h.map ρ).ne_zero he
  have hI : I ≤ RingHom.ker ρ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)
  exact ⟨R ⧸ I, inferInstance, CharP.quotient R p hn, Ideal.Quotient.mk I,
    Ideal.Quotient.lift I ρ hI, Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton, fun _ => rfl⟩

set_option maxHeartbeats 850000 in
lemma liftable_poisson {n : ℕ} {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (ρ : R →+* k) (t : WAlg R n →+* WAlg k n)
    (tc : ∀ a, t (algebraMap R _ a) = algebraMap k _ (ρ a))
    (tv : ∀ i, t (of R i) = of k i)
    (φ : WAlg R n →ₐ[R] WAlg R n)
    (ψ : WAlg k n →ₐ[k] WAlg k n)
    (he : ∀ x, ψ (t x) = t (φ x))
    (N : Symb n k ≃ₗ[k] WAlg k n)
    (oN : OrderingRules N) :
    ∃ f : Phase n → Symb n k,
      (∀ i, ψ (of k i) ^ p = N (expand p (f i))) ∧
      ∀ v w, poissonBracket (f v) (f w) = poissonBracket (X v) (X w) := by
  obtain ⟨S,_,_,r,s,hr,hk,hs⟩ := factor_mod_p p ρ
  obtain ⟨u,uc,uv⟩ := weyl_map r n
  obtain ⟨w,wc,wv⟩ := weyl_map s n
  have square : ∀ x, w (u x) = t x := by
    refine word_induction (fun x => w (u x) = t x) ?_ ?_ ?_ ?_
    · intro a; rw [uc,wc,hs,tc]
    · intro a b ha hb; simp only [map_add,ha,hb]
    · intro a x h; simp only [Algebra.smul_def,map_mul,uc,wc,tc,hs,h]
    · intro i x h; simp only [map_mul,uv,wv,tv,h]
  obtain ⟨χ,eχ⟩ := extend_weyl r u uc uv φ
  obtain ⟨Q,ordQ⟩ := pbw R n
  obtain ⟨M,ordM⟩ := pbw S n
  obtain ⟨F,hF⟩ := center_polynomials M ordM p χ
  have hb := poisson_mod_p Q ordQ M ordM p r u uc uv hk hr φ χ eχ F hF
  refine ⟨fun i => MvPolynomial.map s (F i), ?_, ?_⟩
  · intro i
    have e : w (χ (of S i)) = ψ (of k i) := by rw [← uv,eχ,square,← he,tv]
    rw [← e, ← map_pow, hF, normal_map M N ordM oN s w wc wv, map_expand]
  · intro i j
    rw [← map_bracket, hb, map_bracket, map_X, map_X]

end OMA.PoissonToDixmier

open OMA.PoissonToDixmier

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.poisson_implication := by
  intro n h L _ _
  apply descent n _ L
  intro d
  obtain ⟨B,hB⟩ := uniform_poisson h d
  refine ⟨B, ?_⟩
  intro R _ _ _ k _ p _ _ hp ρ t tc tv φ ψ he N oN hd
  obtain ⟨f,hf,hbr⟩ := liftable_poisson p ρ t tc tv φ ψ he N oN
  have hd' (i) : (f i).totalDegree ≤ d := by
    rw [center_degree N oN p ψ f hf]
    exact hd i
  exact lift_inverse N oN p ψ f hf B (hB k p hp f hd' hbr)
