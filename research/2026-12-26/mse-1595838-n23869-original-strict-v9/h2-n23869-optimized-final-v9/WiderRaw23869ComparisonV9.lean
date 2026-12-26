import WiderRaw23869KnownSupportV4
import WiderRaw23869JoinAllAPV4
import WiderUnsignedEulerLossV3

namespace WiderRaw23869ComparisonV9
open scoped BigOperators
open WiderGlobalUnsignedRankGateV1 WiderStrippedRawAPGateV3 WiderRaw23869SharedV4
open WiderRaw23869IdentitiesV4 WiderRaw23869KnownSupportV4 WiderRaw23869JoinAllAPV4
open WiderRankFastCutoff WiderRankWheelProductV1

private abbrev f := Nat.fib 23870
private abbrev g := Nat.fib 23869
private def L := knownLower.toFinset
private def U := knownUpper.toFinset
private def I := (rows.map Group.rank).toFinset
private def T := f.primeFactors \ L

private def row (r : ℕ) : Group :=
  (rows.find? (fun a => a.rank == r)).getD g1

private noncomputable def fiber (r : ℕ) : Finset ℕ := T.filter (fun p => rank p=r)

private theorem rowsComplete : (WiderSmallDivisor.divs178 23870).toFinset = I := by
  decide +kernel

private theorem rowExact {r : ℕ} (hr : r∈I) : row r∈rows ∧ (row r).rank=r := by
  have hm : r∈rows.map Group.rank := List.mem_toFinset.mp hr
  obtain ⟨a,ha,h⟩ := List.mem_map.mp hm
  have hx : (rows.find? (fun a => a.rank == r)).isSome = true := by
    rw [List.isSome_find?]
    exact List.any_eq_true.mpr ⟨a,ha,beq_iff_eq.mpr h⟩
  cases hf : rows.find? (fun a => a.rank == r) with
  | none => simp only [hf,Option.isSome_none,Bool.false_eq_true] at hx
  | some b =>
    have hbMem : b ∈ rows :=
      List.mem_of_find?_eq_some (p := fun w : Group => w.rank == r) (a := b) (l := rows) hf
    have hbVal : (b.rank == r) = true :=
      List.find?_some (p := fun w : Group => w.rank == r) (a := b) (l := rows) hf
    have hbRank : b.rank = r := (beq_iff_eq (a := b.rank) (b := r)).mp hbVal
    simpa only [row,hf,Option.getD_some] using And.intro hbMem hbRank

private theorem fPos : 0<f := Nat.fib_pos.mpr (by decide)
private theorem gPos : 0<g := Nat.fib_pos.mpr (by decide)

private theorem knownL : L⊆f.primeFactors := by
  intro p hp
  have h := knownLowerFacts (List.mem_toFinset.mp hp)
  exact Nat.mem_primeFactors.mpr ⟨h.1,h.2,ne_of_gt fPos⟩

private theorem knownU : U⊆g.primeFactors := by
  intro p hp
  have h := knownUpperFacts (List.mem_toFinset.mp hp)
  exact Nat.mem_primeFactors.mpr ⟨h.1,h.2,ne_of_gt gPos⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem frontContained : (WiderFrontBridge.front 23870).all
    (fun p => decide (p∈knownLower)) = true := by decide +kernel

private theorem trueResidual {p : ℕ} (hp : p∈T) :
    p.Prime ∧ Hit p 23870 ∧ 1001<p ∧ p∉knownLower := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
  have hbig : 1001<p := by
    by_contra h
    have hb : p≤1001 := by omega
    have hfr : p∈f.primeFactors.filter (fun p => p≤1001) := Finset.mem_filter.mpr ⟨hm,hb⟩
    rw [WiderFrontBridge.front_eq 23870 (by decide)] at hfr
    exact hn (List.mem_toFinset.mpr (of_decide_eq_true
      ((List.all_eq_true.mp frontContained) p (List.mem_toFinset.mp hfr))))
  exact ⟨Nat.prime_of_mem_primeFactors hm,⟨by decide,Nat.dvd_of_mem_primeFactors hm⟩,
    hbig,fun h => hn (List.mem_toFinset.mpr h)⟩

private theorem rankIn {p : ℕ} (hp : p∈T) : rank p∈I := by
  rw [← rowsComplete]
  apply List.mem_toFinset.mpr
  exact (WiderSmallDivisor.divs178_spec (by decide : 0<23870)
      (by decide : 23870<179*179)).mpr
    ⟨(hitRank (trueResidual hp).2.1).1,rankDivides (trueResidual hp).2.1 (trueResidual hp).2.1⟩

private theorem residualStripped {p : ℕ} (hp : p∈T) : p∣Q := by
  have h := trueResidual hp
  refine strippedDivisor h.1 h.2.1.2 knownPowers ?_ splitIdentity
  intro a ha
  refine ⟨(lowerPowerFacts ha).1,?_⟩
  intro e
  exact h.2.2.2 (List.mem_map.mpr ⟨a,ha,e.symm⟩)

private theorem noSmall {p : ℕ} (hp : p∈T) {a : Group} (ha : a∈rows)
    (hRank : rank p=a.rank) : a.boundary≤p := by
  have h := trueResidual hp
  by_cases hbig : 1002<a.boundary
  · have hr : 0<a.rank := hRank ▸ (hitRank h.2.1).1
    have forms := rankForms h.1 (by have := h.2.2.1; omega) h.2.1
    dsimp only at forms
    rw [hRank] at forms
    obtain ⟨hl,hr0⟩ := phaseCoverage ha hbig
    exact pastBoundary hr h.1.one_lt (residualStripped hp) forms hl hr0
  · have := h.2.2.1
    omega

private theorem fiberEuler (r : ℕ) (hr : r∈I) :
    eulerWeight (row r).boundary^(row r).count≤∏ p∈fiber r,eulerWeight p := by
  let a := row r
  have ha : a∈rows := (rowExact hr).1
  have ar : a.rank=r := (rowExact hr).2
  have h := (List.all_eq_true.mp allRowsChecked) a ha
  unfold checkRow at h
  simp only [Bool.and_eq_true] at h
  have hbb := of_decide_eq_true h.1
  have hd : ∀ d∈a.deletions,0<d ∧ d<a.rank ∧ d<2^15 := by
    intro d hx
    exact of_decide_eq_true ((List.all_eq_true.mp h.2.1) d hx)
  have hId := of_decide_eq_true h.2.2.2
  rw [fastFib_eq hbb.2.1, actualLcm a.deletions (fun d hd0 => (hd d hd0).2.2)] at hId
  have hbp : (∏ p∈fiber r,p)∣a.budget := by
    apply productDvdBudget hbb.2.2.2.1
    intro p hp
    obtain ⟨hT,hpR⟩ := Finset.mem_filter.mp hp
    have hh := trueResidual hT
    have hpR' : rank p=a.rank := hpR.trans ar.symm
    refine ⟨hh.1,budgetFactor hh.1 hh.2.1 hpR' a.deletions
      (fun d hm => ⟨(hd d hm).1,(hd d hm).2.1⟩) a.powers ?_ hId⟩
    intro pe hpe
    have hmem := of_decide_eq_true ((List.all_eq_true.mp h.2.2.1) pe hpe)
    refine ⟨(knownLowerFacts hmem).1,?_⟩
    intro e
    exact hh.2.2.2 (by simpa only [e] using hmem)
  apply uniformEuler (by have := hbb.2.2.1; omega) hbb.2.2.2.1 _ hbp hbb.2.2.2.2.1
  intro p hp
  obtain ⟨hT,hpR⟩ := Finset.mem_filter.mp hp
  exact noSmall hT ha (hpR.trans ar.symm)

private def lowerFactor : ℚ := 1-(2609:ℚ)/1000000

private theorem powerTailLower :
    (∏ r∈I,eulerWeight (row r).boundary^(row r).count) ≤ ∏ p∈T,eulerWeight p := by
  have h : (∏ r∈I,∏ p∈fiber r,eulerWeight p) = ∏ p∈T,eulerWeight p :=
    Finset.prod_fiberwise_of_maps_to (fun _ hp => rankIn hp) eulerWeight
  rw [← h]
  apply Finset.prod_le_prod
  · intro r hr
    have hb := List.all_eq_true.mp allRowsChecked (row r) (rowExact hr).1
    have hh : 1≤(row r).boundary := by
      unfold checkRow at hb
      simp only [Bool.and_eq_true] at hb
      have hh0 := of_decide_eq_true hb.1
      have := hh0.2.2.1
      omega
    exact pow_nonneg (eulerWeight_nonneg hh) _
  · exact fun r hr => fiberEuler r hr

private theorem groupBounds {r : ℕ} (hr : r∈I) :
    1≤(row r).boundary ∧ (row r).count*1000000≤(row r).lossUp*(row r).boundary := by
  have hb := List.all_eq_true.mp allRowsChecked (row r) (rowExact hr).1
  unfold checkRow at hb
  simp only [Bool.and_eq_true] at hb
  have hh := of_decide_eq_true hb.1
  exact ⟨by have := hh.2.2.1; omega,hh.2.2.2.2.2⟩

private theorem roundedSum : (∑ r∈I,((row r).lossUp:ℚ))=2609 := by decide +kernel

private theorem tailLower : lowerFactor ≤ ∏ p∈T,eulerWeight p := by
  have hR := WiderUnsignedEulerLossV3.commonDenominator I (fun r => (row r).boundary)
    (fun r => (row r).count) (fun r => (row r).lossUp) 1000000
    (fun _ hr => (groupBounds hr).1) (by decide) (fun _ hr => (groupBounds hr).2)
  rw [roundedSum] at hR
  exact hR.trans powerTailLower

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
private theorem checkedGap :
    (1000000:ℚ)*(∏ p∈U,eulerWeight p) <
      (1618033:ℚ)*(lowerFactor*(∏ p∈L,eulerWeight p)) := by decide +kernel

private theorem lowerTotient :
    (f:ℚ)*(lowerFactor * ∏ p∈L,eulerWeight p) ≤ (f.totient:ℚ) := by
  have eq : (∏ p∈T,eulerWeight p)*(∏ p∈L,eulerWeight p) =
      ∏ p∈f.primeFactors,eulerWeight p := Finset.prod_sdiff knownL
  have hL : 0≤∏ p∈L,eulerWeight p :=
    Finset.prod_nonneg (fun p hp => eulerWeight_nonneg (Nat.prime_of_mem_primeFactors (knownL hp)).one_lt.le)
  rw [Nat.totient_eq_mul_prod_factors]
  change (f:ℚ)*(lowerFactor * ∏ p∈L,eulerWeight p) ≤ (f:ℚ)*∏ p∈f.primeFactors,eulerWeight p
  rw [← eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tailLower hL) (Nat.cast_nonneg _)

private theorem upperTotient :
    (g.totient:ℚ) ≤ (g:ℚ)*(∏ p∈U,eulerWeight p) := by
  rw [Nat.totient_eq_mul_prod_factors]
  change (g:ℚ)*(∏ p∈g.primeFactors,eulerWeight p) ≤ (g:ℚ)*(∏ p∈U,eulerWeight p)
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod_of_subset_of_le_one knownU
      (fun p hp => eulerWeight_nonneg (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      (fun p _ _ => eulerWeight_le_one p)) (Nat.cast_nonneg _)

/-- Exact original adjacent-index comparison at n=23869. -/
theorem comparison : (Nat.fib 23869).totient ≠ (Nat.fib 23870).totient := by
  let rr := WiderFrontBaseline.smallRow 23869 true
  have he : 1618033*g ≤ 1000000*f := WiderResidualData.ratio_from_index rr (by decide)
  have hs : (1618033:ℚ)*(g:ℚ) ≤ (1000000:ℚ)*(f:ℚ) := by exact_mod_cast he
  have hf : 0<(f:ℚ) := by exact_mod_cast fPos
  have hu : 0≤∏ p∈U,eulerWeight p :=
    Finset.prod_nonneg (fun p hp => eulerWeight_nonneg (Nat.prime_of_mem_primeFactors (knownU hp)).one_lt.le)
  have strict : (1618033:ℚ)*(g.totient:ℚ)<(1618033:ℚ)*(f.totient:ℚ) := by
    calc
      _ ≤ (1618033:ℚ)*((g:ℚ)*(∏ p∈U,eulerWeight p)) :=
        mul_le_mul_of_nonneg_left upperTotient (by norm_num)
      _ = ((1618033:ℚ)*(g:ℚ))*(∏ p∈U,eulerWeight p) := by ring
      _ ≤ ((1000000:ℚ)*(f:ℚ))*(∏ p∈U,eulerWeight p) := mul_le_mul_of_nonneg_right hs hu
      _ = (f:ℚ)*((1000000:ℚ)*(∏ p∈U,eulerWeight p)) := by ring
      _ < (f:ℚ)*((1618033:ℚ)*(lowerFactor*(∏ p∈L,eulerWeight p))) :=
        mul_lt_mul_of_pos_left checkedGap hf
      _ = (1618033:ℚ)*((f:ℚ)*(lowerFactor*(∏ p∈L,eulerWeight p))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lowerTotient (by norm_num)
  intro eq
  change g.totient=f.totient at eq
  rw [eq] at strict
  exact (lt_irrefl _) strict

#print axioms noSmall
#print axioms fiberEuler
#print axioms checkedGap
#print axioms comparison
end WiderRaw23869ComparisonV9
