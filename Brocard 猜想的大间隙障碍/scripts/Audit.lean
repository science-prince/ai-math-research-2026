import AllResults
import Lean.Util.CollectAxioms

/-! Independent native axiom audit. No mathematical assumption is introduced. -/
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations : Array Name := #[
    ``BrocardStrengthening.primeFreeRun_to_gap,
    ``BrocardStrengthening.brocardFailure_has_primeFree_block,
    ``BrocardStrengthening.brocardFailure_produces_long_gap,
    ``BrocardStrengthening.nth_prime_succ_gap_at_least_two,
    ``BrocardStrengthening.fourBlock_has_primeFree_block,
    ``BrocardStrengthening.fourBlock_produces_consecutive_gap,
    ``BrocardStrengthening.adaptive_four_blocks_fit,
    ``BrocardStrengthening.adaptive_length_lower_bound,
    ``BrocardStrengthening.brocardFailure_has_adaptive_primeFree_block,
    ``BrocardStrengthening.brocardFailure_produces_adaptive_gap,
    ``BrocardStrengthening.brocardFailure_produces_adaptive_long_gap,
    ``BrocardStrengthening.nth_brocard_failure_produces_long_gap,
    ``BrocardStrengthening.nth_brocard_of_no_long_gap,
    ``BrocardStrengthening.nth_brocard_failure_produces_adaptive_long_gap,
    ``BrocardStrengthening.squareBlockStart,
    ``BrocardStrengthening.squareBlock,
    ``BrocardStrengthening.ConsecutivePrimeGap,
    ``BrocardStrengthening.squareBlockStart_lt_square,
    ``BrocardStrengthening.squareBlock_bounds,
    ``BrocardStrengthening.odd_primes_separated,
    ``BrocardStrengthening.squareBlocks_disjoint,
    ``BrocardStrengthening.brocardFailure_block_in_long_gap,
    ``BrocardStrengthening.weighted_blocks_le_gap_interiors,
    ``BrocardStrengthening.finite_failures_charged_to_long_gaps,
    ``BrocardStrengthening.exists_prime_above,
    ``BrocardStrengthening.nextPrimeAbove,
    ``BrocardStrengthening.nextPrimeAbove_spec,
    ``BrocardStrengthening.nextPrimeAbove_le,
    ``BrocardStrengthening.consecutive_gap_right_eq,
    ``BrocardStrengthening.consecutive_gap_first_injective,
    ``BrocardStrengthening.longGapStarts,
    ``BrocardStrengthening.longGapInteriorMass,
    ``BrocardStrengthening.longGapInteriorMass_mono,
    ``BrocardStrengthening.gap_interiors_le_canonical_mass,
    ``BrocardStrengthening.finite_failures_le_canonical_mass,
    ``BrocardStrengthening.no_failures_of_small_gap_mass,
    ``BrocardStrengthening.nth_prime_image_card,
    ``BrocardStrengthening.finite_indexed_failures_charged_to_long_gaps,
    ``BrocardStrengthening.brocardIntervalPrimeCount,
    ``BrocardStrengthening.brocardFailureIndices,
    ``BrocardStrengthening.brocardFailureCount,
    ``BrocardStrengthening.mem_brocardFailureIndices,
    ``BrocardStrengthening.brocard_failure_count_le_gap_mass,
    ``BrocardStrengthening.brocard_on_prime_range_of_small_gap_mass,
    ``BrocardStrengthening.prime_within_43_below_1000,
    ``BrocardStrengthening.brocard_tail_of_square_root_gap_bound
  ]
  for declaration in declarations do
    let axioms ← Lean.collectAxioms declaration
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} in {declaration}"

#print axioms BrocardStrengthening.primeFreeRun_to_gap
#print axioms BrocardStrengthening.brocardFailure_has_primeFree_block
#print axioms BrocardStrengthening.brocardFailure_produces_long_gap
#print axioms BrocardStrengthening.nth_prime_succ_gap_at_least_two
#print axioms BrocardStrengthening.fourBlock_has_primeFree_block
#print axioms BrocardStrengthening.fourBlock_produces_consecutive_gap
#print axioms BrocardStrengthening.adaptive_four_blocks_fit
#print axioms BrocardStrengthening.adaptive_length_lower_bound
#print axioms BrocardStrengthening.brocardFailure_has_adaptive_primeFree_block
#print axioms BrocardStrengthening.brocardFailure_produces_adaptive_gap
#print axioms BrocardStrengthening.brocardFailure_produces_adaptive_long_gap
#print axioms BrocardStrengthening.nth_brocard_failure_produces_long_gap
#print axioms BrocardStrengthening.nth_brocard_of_no_long_gap
#print axioms BrocardStrengthening.nth_brocard_failure_produces_adaptive_long_gap
#print axioms BrocardStrengthening.squareBlockStart
#print axioms BrocardStrengthening.squareBlock
#print axioms BrocardStrengthening.ConsecutivePrimeGap
#print axioms BrocardStrengthening.squareBlockStart_lt_square
#print axioms BrocardStrengthening.squareBlock_bounds
#print axioms BrocardStrengthening.odd_primes_separated
#print axioms BrocardStrengthening.squareBlocks_disjoint
#print axioms BrocardStrengthening.brocardFailure_block_in_long_gap
#print axioms BrocardStrengthening.weighted_blocks_le_gap_interiors
#print axioms BrocardStrengthening.finite_failures_charged_to_long_gaps
#print axioms BrocardStrengthening.exists_prime_above
#print axioms BrocardStrengthening.nextPrimeAbove
#print axioms BrocardStrengthening.nextPrimeAbove_spec
#print axioms BrocardStrengthening.nextPrimeAbove_le
#print axioms BrocardStrengthening.consecutive_gap_right_eq
#print axioms BrocardStrengthening.consecutive_gap_first_injective
#print axioms BrocardStrengthening.longGapStarts
#print axioms BrocardStrengthening.longGapInteriorMass
#print axioms BrocardStrengthening.longGapInteriorMass_mono
#print axioms BrocardStrengthening.gap_interiors_le_canonical_mass
#print axioms BrocardStrengthening.finite_failures_le_canonical_mass
#print axioms BrocardStrengthening.no_failures_of_small_gap_mass
#print axioms BrocardStrengthening.nth_prime_image_card
#print axioms BrocardStrengthening.finite_indexed_failures_charged_to_long_gaps
#print axioms BrocardStrengthening.brocardIntervalPrimeCount
#print axioms BrocardStrengthening.brocardFailureIndices
#print axioms BrocardStrengthening.brocardFailureCount
#print axioms BrocardStrengthening.mem_brocardFailureIndices
#print axioms BrocardStrengthening.brocard_failure_count_le_gap_mass
#print axioms BrocardStrengthening.brocard_on_prime_range_of_small_gap_mass
#print axioms BrocardStrengthening.prime_within_43_below_1000
#print axioms BrocardStrengthening.brocard_tail_of_square_root_gap_bound
