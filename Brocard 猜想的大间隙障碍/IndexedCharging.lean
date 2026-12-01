import FiniteCharging
import NthPrimeBridge

/-! Finite charging for sets of zero-based prime indices, excluding index zero. -/

open scoped BigOperators

namespace BrocardStrengthening

/-- Passing from zero-based prime indices to their primes preserves cardinality. -/
theorem nth_prime_image_card (N : Finset ℕ) :
    (N.image (fun n => n.nth Nat.Prime)).card = N.card := by
  exact Finset.card_image_of_injective N
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

/-- Each selected index is at least one, so its prime is at least three.
The actual consecutive-prime gaps in `G` are counted once even when several
failed indices charge to the same gap. Both the weighted and counting bounds
are inherited from `finite_failures_charged_to_long_gaps`. -/
theorem finite_indexed_failures_charged_to_long_gaps (N : Finset ℕ)
    (P U : ℕ)
    (hindex : ∀ n ∈ N, 1 ≤ n)
    (hlower : ∀ n ∈ N, P ≤ n.nth Nat.Prime)
    (hupper : ∀ n ∈ N, n.nth Nat.Prime ≤ U)
    (hbad : ∀ n ∈ N,
      ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
        (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4) :
    ∃ G : Finset (ℕ × ℕ),
      (∀ d ∈ G, ConsecutivePrimeGap d ∧ d.1 < (U + 2) ^ 2 ∧
        P + 2 ≤ d.2 - d.1 ∧ d.1 < (d.2 - d.1) ^ 2) ∧
      (∑ n ∈ N, (n.nth Nat.Prime + 1)) ≤
        (∑ d ∈ G, (d.2 - d.1 - 1)) ∧
      (P + 1) * N.card ≤ (∑ d ∈ G, (d.2 - d.1 - 1)) := by
  classical
  let f : ℕ → ℕ := fun n => n.nth Nat.Prime
  let F : Finset ℕ := N.image f
  have hinj : Function.Injective f :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hex : ∀ p : ℕ, ∃ n : ℕ, p ∈ F → n ∈ N ∧ f n = p := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨n, hn, hnp⟩ := Finset.mem_image.mp hp
      exact ⟨n, fun _ => ⟨hn, hnp⟩⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose k hk using hex
  let q : ℕ → ℕ := fun p => (k p + 1).nth Nat.Prime
  have hprime : ∀ p ∈ F, p.Prime := by
    intro p hp
    obtain ⟨n, _hn, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime n
  have hthree : ∀ p ∈ F, 3 ≤ p := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    have hn1 := hindex n hn
    have h := Nat.add_two_le_nth_prime n
    dsimp [f]
    omega
  have hlower' : ∀ p ∈ F, P ≤ p := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact hlower n hn
  have hupper' : ∀ p ∈ F, p ≤ U := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact hupper n hn
  have hstep : ∀ p ∈ F, p + 2 ≤ q p := by
    intro p hp
    have h := nth_prime_succ_gap_at_least_two (k p)
      (hindex (k p) (hk p hp).1)
    change f (k p) + 2 ≤ q p at h
    rwa [(hk p hp).2] at h
  have hbad' : ∀ p ∈ F,
      ((Finset.Ioo (p ^ 2) ((q p) ^ 2)).filter Nat.Prime).card < 4 := by
    intro p hp
    have h := hbad (k p) (hk p hp).1
    change ((Finset.Ioo ((f (k p)) ^ 2)
      ((q p) ^ 2)).filter Nat.Prime).card < 4 at h
    rwa [(hk p hp).2] at h
  obtain ⟨G, hG, hweighted, hcount⟩ :=
    finite_failures_charged_to_long_gaps F q P U
      hprime hthree hlower' hupper' hstep hbad'
  refine ⟨G, hG, ?_, ?_⟩
  · have hsum : (∑ p ∈ F, (p + 1)) =
        ∑ n ∈ N, (n.nth Nat.Prime + 1) := by
      exact Finset.sum_image (fun _ _ _ _ h => hinj h)
    rwa [hsum] at hweighted
  · have hcard : F.card = N.card := nth_prime_image_card N
    rwa [hcard] at hcount

#print axioms nth_prime_image_card
#print axioms finite_indexed_failures_charged_to_long_gaps

end BrocardStrengthening
