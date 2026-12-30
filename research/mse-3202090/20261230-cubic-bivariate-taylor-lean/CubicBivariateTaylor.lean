
namespace CubicBivariateTaylor

open CubicDeterminantConstants Lean.Grind

/-- First degrees on the indicated second-degree layer. -/
def layer (c : Nat) : List (Nat×Nat) → List Nat
  | [] => []
  | (a,b)::ds => if b=c then a::layer c ds else layer c ds

theorem mem_layer (c d : Nat) (ds : List (Nat×Nat)) :
    d∈layer c ds ↔ (d,c)∈ds := by
  induction ds with
  | nil => simp [layer]
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases e : b=c
    · subst b
      simp [layer,ih]
    · simp [layer,e,ih,Ne.symm e]

theorem layer_nodup (c : Nat) (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    (layer c ds).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨nf,nt⟩ := List.nodup_cons.mp hn
    have hd := ih nt
    by_cases e : b=c
    · subst b
      simp only [layer,if_true]
      exact List.nodup_cons.mpr ⟨fun h=>nf ((mem_layer c a ds).mp h),hd⟩
    · simpa only [layer,e,if_false] using hd

theorem layer_budgets (ds : List (Nat×Nat)) :
    (layer 0 ds).length+(layer 1 ds).length≤ds.length ∧
    (layer 0 ds).sum+(layer 1 ds).sum≤(ds.map Prod.fst).sum ∧
    2*ds.length≤(ds.map Prod.snd).sum+2*(layer 0 ds).length+(layer 1 ds).length := by
  induction ds with
  | nil => decide
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases h0 : b=0
    · subst b
      simp only [layer,if_true,Nat.zero_ne_one,if_false,List.length_cons,
        List.map_cons,List.sum_cons,Nat.zero_add]
      omega
    · by_cases h1 : b=1
      · subst b
        simp only [layer,if_true,Nat.one_ne_zero,if_false,List.length_cons,
          List.map_cons,List.sum_cons]
        omega
      · simp only [layer,h0,h1,if_false,List.length_cons,List.map_cons,List.sum_cons]
        omega

theorem scaled_two_layer_identity (n h0 h1 : Int) :
    2*(80000*(h0^2+h1^2)+82400*n*(h1+2*(n-h0-h1))-70591*n^2) =
      (400*h0-303*n)^2+(400*h1-97*n)^2+87200*n*(n-h0-h1) := by
  grind only

theorem scaled_two_layer_weight (n h0 h1 d0 d1 d e : Int)
    (hn : 0≤n) (hs : h0+h1≤n) (hd : d0+d1≤d) (he : h1+2*(n-h0-h1)≤e)
    (h0d : h0^2≤2*d0+h0) (h1d : h1^2≤2*d1+h1) :
    70591*n^2≤160000*d+82400*n*e+80000*n := by
  have e0 := scaled_two_layer_identity n h0 h1
  have sq1 := Int.sq_nonneg (400*h0-303*n)
  have sq2 := Int.sq_nonneg (400*h1-97*n)
  have rem : 0≤87200*n*(n-h0-h1) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hn) (by omega)
  have bl : 70591*n^2≤80000*(h0^2+h1^2)+82400*n*(h1+2*(n-h0-h1)) := by omega
  have w0 : h0^2+h1^2≤2*d+n := by omega
  have w1 := Int.mul_le_mul_of_nonneg_left w0 (by decide : (0:Int)≤80000)
  have w2 := Int.mul_le_mul_of_nonneg_left he
    (Int.mul_nonneg (by decide : (0:Int)≤82400) hn)
  have e1 : 80000*(2*d+n)=160000*d+80000*n := by grind only
  rw [e1] at w1
  omega

/-- The weighted distinct-pair support gap, multiplied by 160000. -/
theorem distinct_pairs_have_weight (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    70591*ds.length^2 ≤
      160000*(ds.map Prod.fst).sum+82400*ds.length*(ds.map Prod.snd).sum+80000*ds.length := by
  obtain ⟨hs,hd,he⟩ := layer_budgets ds
  let n := ds.length
  let r0 := (layer 0 ds).length
  let r1 := (layer 1 ds).length
  let d := (ds.map Prod.fst).sum
  let e := (ds.map Prod.snd).sum
  let d0 := (layer 0 ds).sum
  let d1 := (layer 1 ds).sum
  have h0 := distinct_orders_weight (layer 0 ds) (layer_nodup 0 ds hn)
  have h1 := distinct_orders_weight (layer 1 ds) (layer_nodup 1 ds hn)
  change r0+r1≤n at hs
  change d0+d1≤d at hd
  change 2*n≤e+2*r0+r1 at he
  change 2*d0+r0≥r0*r0 at h0
  change 2*d1+r1≥r1*r1 at h1
  have z := scaled_two_layer_weight n r0 r1 d0 d1 d e (by omega) (by omega) (by omega)
    (by omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
  change 70591*n^2≤160000*d+82400*n*e+80000*n
  rw [←Int.ofNat_le]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((70591:Nat):Int)=70591 by rfl,
    show ((160000:Nat):Int)=160000 by rfl,show ((82400:Nat):Int)=82400 by rfl,
    show ((80000:Nat):Int)=80000 by rfl] using z


section Coefficients

variable {F J : Type} [Field F]
attribute [local instance] Semiring.natCast

def bivariateRowWeight (m a b : F) (k d c : Nat) : F :=
  taylorRowWeight m a k d * (b^c*((fac c:F)⁻¹))

def normalizedBivariateRows {n : Nat} (z r : J→F) (ds cs : List Nat) :
    Fin n→J→F := fun i j => z j^(degAt ds i)*r j^(degAt cs i)

def bivariateRows {n : Nat} (m : F) (a b : Fin n→F) (k : Fin n→Nat)
    (z r : J→F) (ds cs : List Nat) : Fin n→J→F :=
  scaleSeriesRows (fun i => bivariateRowWeight m (a i) (b i) (k i) (degAt ds i) (degAt cs i))
    (normalizedBivariateRows z r ds cs)

theorem pair_degree_sum {n D C : Nat} (ds cs : List Nat)
    (hd : ds∈degreeCompositions n D) (hc : cs∈degreeCompositions n C)
    (inj : Function.Injective (fun i : Fin n => (degAt ds i,degAt cs i))) :
    70591*n^2≤160000*D+82400*n*C+80000*n := by
  let ps := (List.finRange n).map (fun i =>(degAt ds i,degAt cs i))
  have pd : ps.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp (fun h e=>h (inj e))
  have b := distinct_pairs_have_weight ps pd
  obtain ⟨dl,dv⟩ := (mem_degreeCompositions n D ds).mp hd
  obtain ⟨cl,cv⟩ := (mem_degreeCompositions n C cs).mp hc
  simpa only [ps,List.length_map,List.length_finRange,List.map_map,Function.comp_def,
    degree_vector_list n ds dl,degree_vector_list n cs cl,dv,cv] using b

theorem bivariate_term_zero {n D C : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : J→F) (ds cs : List Nat)
    (hd : ds∈degreeCompositions n D) (hc : cs∈degreeCompositions n C)
    (low : 160000*D+82400*n*C+80000*n<70591*n^2)
    (alt : ∀ M : Fin n→J→F, ∀ i j, i≠j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→J→F, ∀ w : Fin n→F,det M=0 → det (scaleSeriesRows w M)=0) :
    det (bivariateRows m a b k z r ds cs)=0 := by
  unfold bivariateRows
  apply scale
  apply Classical.byContradiction
  intro hz
  have inj : Function.Injective (fun i : Fin n =>(degAt ds i,degAt cs i)) := by
    intro i j e
    apply Classical.byContradiction
    intro neq
    apply hz
    apply alt _ _ _ neq
    intro t
    have e0 : degAt ds i=degAt ds j := congrArg Prod.fst e
    have e1 : degAt cs i=degAt cs j := congrArg Prod.snd e
    simp only [normalizedBivariateRows,e0,e1]
  exact Nat.not_lt_of_le (pair_degree_sum ds cs hd hc inj) low

def finiteBivarCoefficient {n : Nat} (det : (Fin n→J→F)→F) (m : F)
    (a b : Fin n→F) (k : Fin n→Nat) (z r : J→F) (D C : Nat) : F :=
  ((degreeCompositions n D).map (fun ds =>
    ((degreeCompositions n C).map (fun cs => det (bivariateRows m a b k z r ds cs))).sum)).sum

theorem sum_of_zero_terms {I : Type} (xs : List I) (f : I→F) (h : ∀ i∈xs,f i=0) :
    (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,ih (fun i e=>h i (List.mem_cons_of_mem a e))]
    exact Semiring.add_zero _

/-- Actual finite bivariate Cauchy coefficient below the weighted gap. -/
theorem finiteBivarCoefficient_zero {n : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→F) (k : Fin n→Nat) (z r : J→F) (D C : Nat)
    (low : 160000*D+82400*n*C+80000*n<70591*n^2)
    (alt : ∀ M : Fin n→J→F, ∀ i j, i≠j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→J→F, ∀ w : Fin n→F,det M=0 → det (scaleSeriesRows w M)=0) :
    finiteBivarCoefficient det m a b k z r D C=0 := by
  unfold finiteBivarCoefficient
  apply sum_of_zero_terms
  intro ds hd
  apply sum_of_zero_terms
  intro cs hc
  exact bivariate_term_zero det m a b k z r ds cs hd hc low alt scale

end Coefficients

def twentyBandGain : Rat :=
  ((List.range 18).map (fun j =>
    let h := j+2
    ((natRat h/20-8/100)^2-3/100000)/(natRat (h+1)))).sum

theorem exact_twenty_band_gain : twentyBandGain = (70699958039:Rat)/221707200000 := by
  decide +kernel

theorem twenty_band_gain_gt : (315:Rat)/1000<twentyBandGain := by
  rw [exact_twenty_band_gain]
  decide +kernel

theorem exact_bivariate_sigma :
    1-(1-(103:Rat)/200)^2/2=(70591:Rat)/80000 := by decide +kernel

end CubicBivariateTaylor

#print axioms CubicBivariateTaylor.mem_layer
#print axioms CubicBivariateTaylor.layer_nodup
#print axioms CubicBivariateTaylor.layer_budgets
#print axioms CubicBivariateTaylor.scaled_two_layer_identity
#print axioms CubicBivariateTaylor.scaled_two_layer_weight
#print axioms CubicBivariateTaylor.distinct_pairs_have_weight

#print axioms CubicBivariateTaylor.pair_degree_sum
#print axioms CubicBivariateTaylor.bivariate_term_zero
#print axioms CubicBivariateTaylor.sum_of_zero_terms
#print axioms CubicBivariateTaylor.finiteBivarCoefficient_zero
#print axioms CubicBivariateTaylor.exact_twenty_band_gain
#print axioms CubicBivariateTaylor.twenty_band_gain_gt
#print axioms CubicBivariateTaylor.exact_bivariate_sigma
