import WiderH2AdaptiveDevCore
import WiderRankWheelProductV1
import Mathlib.Data.Nat.Find

/-! Generic support for a global exclusion product and rank-local cardinal bounds.
No problem-specific arithmetic or signed/reciprocity hypothesis is used here. -/
namespace WiderGlobalUnsignedRankGateV1
open scoped BigOperators
open WiderRankWheelProductV1

abbrev Hit (p n : ℕ) : Prop := 0 < n ∧ p ∣ Nat.fib n

noncomputable def rank (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ d, Hit p d then Nat.find h else 0

theorem exactRank {p : ℕ} (h : ∃ d, Hit p d) : rank p = Nat.find h := by
  classical
  simp only [rank,dif_pos h]

theorem hitRank {p m : ℕ} (h : Hit p m) : Hit p (rank p) := by
  let he : ∃ d, Hit p d := ⟨m,h⟩
  rw [exactRank he]
  exact Nat.find_spec he

theorem rankNoSmaller {p m d : ℕ} (h : Hit p m) (hd : 0<d)
    (hsmall : d<rank p) : ¬ p∣Nat.fib d := by
  let he : ∃ d, Hit p d := ⟨m,h⟩
  rw [exactRank he] at hsmall
  intro hv
  exact Nat.find_min he hsmall ⟨hd,hv⟩

theorem rankDivides {p m n : ℕ} (hm : Hit p m) (hn : Hit p n) : rank p∣n := by
  let he : ∃ d, Hit p d := ⟨m,hm⟩
  have hr := hitRank hm
  let g := (rank p).gcd n
  have hpos : 0<g := Nat.gcd_pos_of_pos_left _ hr.1
  have hg : p∣Nat.fib g := by
    change p∣Nat.fib ((rank p).gcd n)
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hr.2 hn.2
  have hL : rank p≤g := by
    rw [exactRank he]
    exact Nat.find_min' he ⟨hpos,hg⟩
  have eqG : g=rank p := le_antisymm (Nat.le_of_dvd hr.1 (Nat.gcd_dvd_left _ _)) hL
  exact eqG ▸ Nat.gcd_dvd_right (rank p) n

theorem rankForms {p m : ℕ} (hp : p.Prime) (hp5 : 5<p) (hm : Hit p m) :
    let r := rank p
    (∃ j : ℕ,p=1+r*j) ∨ (∃ j : ℕ,p=r-1+r*j) := by
  let r := rank p
  change (∃ j : ℕ,p=1+r*j) ∨ (∃ j : ℕ,p=r-1+r*j)
  have hr : 0<r := (hitRank hm).1
  rcases WiderFibRankResidue.fib_prime_neighbors p hp hp5 with ha | hb
  · obtain ⟨j,hj⟩ : r∣p-1 := rankDivides hm ⟨by omega,ha⟩
    exact Or.inl ⟨j,by omega⟩
  · obtain ⟨j,hj⟩ : r∣p+1 := rankDivides hm ⟨by omega,hb⟩
    cases j with
    | zero => simp only [Nat.mul_zero] at hj; omega
    | succ j =>
      rw [Nat.mul_succ] at hj
      exact Or.inr ⟨j,by omega⟩

/-- No certificate assumption that every candidate is prime. Duplicates are harmless. -/
def apCandidates (r C wheel : ℕ) : List ℕ :=
  (((List.range (C/r+1)).map (fun j => 1+r*j)) ++
   ((List.range (C/r+1)).map (fun j => r-1+r*j))).filter
     (fun q => decide (1001<q ∧ q<C ∧ q.Coprime wheel))

theorem candidateMembership {p r C wheel : ℕ}
    (hr : 0<r) (hp : 1001<p) (hb : p<C) (hw : p.Coprime wheel)
    (ha : (∃ j : ℕ,p=1+r*j) ∨ (∃ j : ℕ,p=r-1+r*j)) :
    p∈apCandidates r C wheel := by
  unfold apCandidates
  refine List.mem_filter.mpr ⟨?_,decide_eq_true_eq.mpr ⟨hp,hb,hw⟩⟩
  have lift {a j : ℕ} (h : p=a+r*j) :
      p∈(List.range (C/r+1)).map (fun j => a+r*j) := by
    have hmul : j*r≤C := by rw [Nat.mul_comm]; omega
    have hle : j≤C/r := (Nat.le_div_iff_mul_le hr).mpr hmul
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),h.symm⟩
  rcases ha with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact List.mem_append.mpr (Or.inl (lift hj))
  · exact List.mem_append.mpr (Or.inr (lift hj))

theorem dvdListProduct {p : ℕ} {S : List ℕ} (h : p∈S) : p∣S.prod := by
  induction S with
  | nil => simp at h
  | cons a t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with hp | htail
    · rw [← hp]
      exact Nat.dvd_mul_right p _
    · exact (ih htail).trans (Nat.dvd_mul_left t.prod a)

theorem excludedByGcd {f p : ℕ} {A : List ℕ}
    (hP : 1<p) (hf : p∣f) (hG : Nat.gcd f A.prod=1) : p∉A := by
  intro h
  have hd : p∣1 := by
    rw [← hG]
    exact Nat.dvd_gcd hf (dvdListProduct h)
  exact (not_le_of_gt hP) (Nat.le_of_dvd (by decide : 0<1) hd)

theorem admittedCoprime {p : ℕ} (hp : p.Prime) (W : List ℕ)
    (hAvoid : ∀ a∈W, ¬p∣a) : p.Coprime W.prod := by
  induction W with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨hp.coprime_iff_not_dvd.mpr (hAvoid a (List.mem_cons_self ..)),
       ih (fun q hq => hAvoid q (List.mem_cons_of_mem a hq))⟩

def fibLcm : List ℕ → ℕ
  | [] => 1
  | d::ds => Nat.lcm (Nat.fib d) (fibLcm ds)

theorem avoidInherited {p m r : ℕ} (hp : p.Prime) (hm : Hit p m)
    (hr : rank p=r) (ds : List ℕ) (hs : ∀ d∈ds,0<d ∧ d<r) :
    ¬p∣fibLcm ds := by
  induction ds with
  | nil => exact hp.not_dvd_one
  | cons d ds ih =>
    intro h
    have hmul : p∣Nat.fib d*fibLcm ds :=
      h.trans (Nat.lcm_dvd_mul (Nat.fib d) (fibLcm ds))
    have hd := hs d (List.mem_cons_self ..)
    have hd' : d<rank p := hr.symm ▸ hd.2
    exact (hp.dvd_mul.mp hmul).elim
      (rankNoSmaller hm hd.1 hd') (ih (fun j hj => hs j (List.mem_cons_of_mem d hj)))

theorem avoidPowers {p : ℕ} (hp : p.Prime) (G : List (ℕ×ℕ))
    (hs : ∀ a∈G, a.1.Prime ∧ p≠a.1) : ¬p∣(G.map (fun a => a.1^a.2)).prod := by
  induction G with
  | nil => exact hp.not_dvd_one
  | cons a xs ih =>
    change ¬p∣a.1^a.2*(xs.map (fun b => b.1^b.2)).prod
    have ha := hs a (List.mem_cons_self ..)
    refine hp.not_dvd_mul ?_ (ih (fun b hb => hs b (List.mem_cons_of_mem a hb)))
    intro h
    exact ha.2 ((Nat.prime_dvd_prime_iff_eq hp ha.1).mp (hp.dvd_of_dvd_pow h))

theorem budgetFactor {p m r B : ℕ} (hp : p.Prime) (hm : Hit p m)
    (hr : rank p=r) (ds : List ℕ) (hs : ∀ d∈ds,0<d ∧ d<r)
    (G : List (ℕ×ℕ)) (hG : ∀ a∈G,a.1.Prime ∧ p≠a.1)
    (hEq : Nat.fib r=B*(fibLcm ds*(G.map (fun a => a.1^a.2)).prod)) : p∣B := by
  have h : p∣Nat.fib r := hr ▸ (hitRank hm).2
  rw [hEq] at h
  exact (hp.dvd_mul.mp h).resolve_right
    (hp.not_dvd_mul (avoidInherited hp hm hr ds hs) (avoidPowers hp G hG))

theorem productDvdBudget {S : Finset ℕ} {B : ℕ} (hb : 0<B)
    (h : ∀ p∈S,p.Prime ∧ p∣B) : (∏ p∈S,p)∣B := by
  have hSub : S⊆B.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2,ne_of_gt hb⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _)

theorem uniformEuler {S : Finset ℕ} {B C k : ℕ}
    (hC : 1≤C) (hB : 0<B) (hS : ∀ p∈S,C≤p)
    (hD : (∏ p∈S,p)∣B) (hPow : B<C^(k+1)) :
    eulerWeight C^k≤∏ p∈S,eulerWeight p := by
  have hprod : (∏ _∈S,C)≤∏ p∈S,p := Finset.prod_le_prod' (fun p hp => hS p hp)
  rw [Finset.prod_const] at hprod
  have hcard : S.card≤k := by
    by_contra h
    have hp : C^(k+1)≤C^S.card := Nat.pow_le_pow_right (by omega) (by omega)
    exact (not_le_of_gt hPow) (hp.trans (hprod.trans (Nat.le_of_dvd hB hD)))
  calc
    _ ≤ eulerWeight C^S.card :=
      pow_le_pow_of_le_one (eulerWeight_nonneg hC) (eulerWeight_le_one _) hcard
    _ = ∏ _∈S,eulerWeight C := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => eulerWeight_nonneg hC)
      (fun p hp => eulerWeight_mono hC (hS p hp))

#print axioms rankForms
#print axioms candidateMembership
#print axioms excludedByGcd
#print axioms admittedCoprime
#print axioms budgetFactor
#print axioms productDvdBudget
#print axioms uniformEuler
end WiderGlobalUnsignedRankGateV1
