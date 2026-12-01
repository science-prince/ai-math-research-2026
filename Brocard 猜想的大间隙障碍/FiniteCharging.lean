import PrimeGapFromBrocardFailure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-! Finite, weighted charging of Brocard failures to actual prime gaps. -/

open scoped BigOperators

namespace BrocardStrengthening

def squareBlockStart (p : ℕ) (j : Fin 4) : ℕ :=
  p ^ 2 + j.val * (p + 1)

def squareBlock (p : ℕ) (j : Fin 4) : Finset ℕ :=
  Finset.Ioc (squareBlockStart p j) (squareBlockStart p j + (p + 1))

def ConsecutivePrimeGap (g : ℕ × ℕ) : Prop :=
  g.1.Prime ∧ g.2.Prime ∧ g.1 < g.2 ∧
    ∀ t : ℕ, g.1 < t → t < g.2 → ¬ t.Prime

@[simp] theorem squareBlock_card (p : ℕ) (j : Fin 4) :
    (squareBlock p j).card = p + 1 := by
  simp [squareBlock]

theorem squareBlockStart_lt_square (p : ℕ) (j : Fin 4) :
    squareBlockStart p j < (p + 2) ^ 2 := by
  have hj : j.val ≤ 3 := by omega
  have hmul := Nat.mul_le_mul_right (p + 1) hj
  have htop : p ^ 2 + 4 * (p + 1) = (p + 2) ^ 2 := by ring1
  dsimp [squareBlockStart]
  omega

theorem squareBlock_bounds {p x : ℕ} {j : Fin 4} (hx : x ∈ squareBlock p j) :
    p ^ 2 < x ∧ x ≤ (p + 2) ^ 2 := by
  have hx' : squareBlockStart p j < x ∧
      x ≤ squareBlockStart p j + (p + 1) := Finset.mem_Ioc.mp hx
  have hj : j.val ≤ 3 := by omega
  have hmul := Nat.mul_le_mul_right (p + 1) hj
  have htop : p ^ 2 + 4 * (p + 1) = (p + 2) ^ 2 := by ring1
  dsimp [squareBlockStart] at hx'
  constructor <;> omega

theorem odd_primes_separated {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := (Nat.Prime.odd_iff hp).2 hp3
  obtain ⟨b, hb⟩ := (Nat.Prime.odd_iff hq).2 hq3
  omega

theorem squareBlocks_disjoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q) (j k : Fin 4) :
    Disjoint (squareBlock p j) (squareBlock q k) := by
  apply Finset.disjoint_left.mpr
  intro x hxp hxq
  have hpx := squareBlock_bounds hxp
  have hqx := squareBlock_bounds hxq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hsep := odd_primes_separated hp hq hp3 hq3 hlt
    have hsq := Nat.pow_le_pow_left hsep 2
    omega
  · have hsep := odd_primes_separated hq hp hq3 hp3 hgt
    have hsq := Nat.pow_le_pow_left hsep 2
    omega

/-- Retain containment of the whole empty block, which is needed for charging. -/
theorem brocardFailure_block_in_long_gap (p q : ℕ) (hp : 3 ≤ p)
    (hpq : p + 2 ≤ q)
    (hbad : ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∃ g : ℕ × ℕ, ConsecutivePrimeGap g ∧
      g.1 < (p + 2) ^ 2 ∧ p + 2 ≤ g.2 - g.1 ∧
      g.1 < (g.2 - g.1) ^ 2 ∧
      squareBlock p j ⊆ Finset.Ioo g.1 g.2 := by
  obtain ⟨j, hj⟩ := brocardFailure_has_primeFree_block p q hp hpq hbad
  have hend : squareBlockStart p j + (p + 1) =
      p ^ 2 + (j.val + 1) * (p + 1) := by
    dsimp [squareBlockStart]
    ring1
  have ha : 2 ≤ squareBlockStart p j := by
    have hsq : 4 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ p) 2
    dsimp [squareBlockStart]
    omega
  have hfree : ∀ x : ℕ, squareBlockStart p j < x →
      x ≤ squareBlockStart p j + (p + 1) → ¬ x.Prime := by
    intro x hxL hxU
    apply hj x hxL
    rwa [← hend]
  obtain ⟨r, s, hr, hs, hra, hsend, hgap, hbetween⟩ :=
    primeFreeRun_to_gap (squareBlockStart p j) (p + 1) ha hfree
  have hrLoc : r < (p + 2) ^ 2 :=
    lt_of_le_of_lt hra (squareBlockStart_lt_square p j)
  have hgap' : p + 2 ≤ s - r := by omega
  have hrSq : r < (s - r) ^ 2 :=
    lt_of_lt_of_le hrLoc (Nat.pow_le_pow_left hgap' 2)
  refine ⟨j, (r, s), ⟨hr, hs, by omega, hbetween⟩, hrLoc, hgap', hrSq, ?_⟩
  intro x hx
  have hx' := Finset.mem_Ioc.mp hx
  exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩

/-- The union is counted once even if several blocks use the same prime gap. -/
theorem weighted_blocks_le_gap_interiors (F : Finset ℕ)
    (j : ℕ → Fin 4) (g : ℕ → ℕ × ℕ)
    (hprime : ∀ p ∈ F, p.Prime) (hthree : ∀ p ∈ F, 3 ≤ p)
    (hcover : ∀ p ∈ F, squareBlock p (j p) ⊆ Finset.Ioo (g p).1 (g p).2) :
    (∑ p ∈ F, (p + 1)) ≤
      ∑ d ∈ F.image g, (d.2 - d.1 - 1) := by
  classical
  have hdisj : (F : Set ℕ).PairwiseDisjoint (fun p => squareBlock p (j p)) := by
    intro p hp q hq hpq
    exact squareBlocks_disjoint (hprime p hp) (hprime q hq)
      (hthree p hp) (hthree q hq) hpq (j p) (j q)
  have hsubset : F.biUnion (fun p => squareBlock p (j p)) ⊆
      (F.image g).biUnion (fun d => Finset.Ioo d.1 d.2) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨g p, Finset.mem_image_of_mem g hp, hcover p hp hxp⟩
  calc
    (∑ p ∈ F, (p + 1)) = (F.biUnion (fun p => squareBlock p (j p))).card := by
      rw [Finset.card_biUnion hdisj]
      simp only [squareBlock_card]
    _ ≤ ((F.image g).biUnion (fun d => Finset.Ioo d.1 d.2)).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ d ∈ F.image g, (d.2 - d.1 - 1) := by
      simpa using
        (Finset.card_biUnion_le (s := F.image g)
          (t := fun d : ℕ × ℕ => Finset.Ioo d.1 d.2))

/-- A fully finite charging bound for any specified set of Brocard failures. -/
theorem finite_failures_charged_to_long_gaps (F : Finset ℕ)
    (q : ℕ → ℕ) (P U : ℕ)
    (hprime : ∀ p ∈ F, p.Prime) (hthree : ∀ p ∈ F, 3 ≤ p)
    (hlower : ∀ p ∈ F, P ≤ p) (hupper : ∀ p ∈ F, p ≤ U)
    (hstep : ∀ p ∈ F, p + 2 ≤ q p)
    (hbad : ∀ p ∈ F,
      ((Finset.Ioo (p ^ 2) ((q p) ^ 2)).filter Nat.Prime).card < 4) :
    ∃ G : Finset (ℕ × ℕ),
      (∀ d ∈ G, ConsecutivePrimeGap d ∧ d.1 < (U + 2) ^ 2 ∧
        P + 2 ≤ d.2 - d.1 ∧ d.1 < (d.2 - d.1) ^ 2) ∧
      (∑ p ∈ F, (p + 1)) ≤ (∑ d ∈ G, (d.2 - d.1 - 1)) ∧
      (P + 1) * F.card ≤ (∑ d ∈ G, (d.2 - d.1 - 1)) := by
  classical
  have hw : ∀ p : ℕ, ∃ j : Fin 4, ∃ d : ℕ × ℕ, p ∈ F →
      ConsecutivePrimeGap d ∧ d.1 < (p + 2) ^ 2 ∧
      p + 2 ≤ d.2 - d.1 ∧ d.1 < (d.2 - d.1) ^ 2 ∧
      squareBlock p j ⊆ Finset.Ioo d.1 d.2 := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨j, d, hd⟩ := brocardFailure_block_in_long_gap p (q p)
        (hthree p hp) (hstep p hp) (hbad p hp)
      exact ⟨j, d, fun _ => hd⟩
    · exact ⟨0, (0, 0), fun h => False.elim (hp h)⟩
  choose j g hg using hw
  have hweighted := weighted_blocks_le_gap_interiors F j g hprime hthree
    (fun p hp => (hg p hp).2.2.2.2)
  refine ⟨F.image g, ?_, hweighted, ?_⟩
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hspec := hg p hp
    refine ⟨hspec.1, ?_, ?_, hspec.2.2.2.1⟩
    · exact lt_of_lt_of_le hspec.2.1
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hupper p hp) 2) 2)
    · exact le_trans (Nat.add_le_add_right (hlower p hp) 2) hspec.2.2.1
  · calc
      (P + 1) * F.card = ∑ _p ∈ F, (P + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ F, (p + 1) :=
        Finset.sum_le_sum (fun p hp => Nat.add_le_add_right (hlower p hp) 1)
      _ ≤ ∑ d ∈ F.image g, (d.2 - d.1 - 1) := hweighted

#print axioms squareBlocks_disjoint
#print axioms brocardFailure_block_in_long_gap
#print axioms weighted_blocks_le_gap_interiors
#print axioms finite_failures_charged_to_long_gaps

end BrocardStrengthening
