# Verification

Lean 4.33.1 was run locally with the version and commit shown below. No Mathlib cache, Codex, remote CI, Colab, GitHub mutations, or public submissions were used. Pinned strict check: concatenate Core.lean and AXIOMS.txt, then pipe into `lean --stdin --trust=0 --threads=1`. Exit 0. 41 declarations were audited: allowed axioms only (propext, Classical.choice, Quot.sound). The no-sorry check additionally rejects sorryAx, extra axioms and native_decide.

Independent replay: `python3 -B replay.py`, exit 0. Literal backtracking checks the append rule without assuming the multiplicity inequalities or the block method. The blocked-set DP and the blocked-state max-plus matrix powering implement a separate method from the rainbow-star knapsack and the residue optimiser. Both score methods use exact integers or exact rational arithmetic. The replay also explicitly constructs the token matchings and prunes the edges, schedules stars in two orders, and verifies the words against the literal rule. The graph result is not inferred from the finite tests.

## Actual Lean output

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
'MO138287Rainbow.mass_nil' does not depend on any axioms
'MO138287Rainbow.loss_nil' does not depend on any axioms
'MO138287Rainbow.mass_cons' does not depend on any axioms
'MO138287Rainbow.loss_cons' does not depend on any axioms
'MO138287Rainbow.mass_append' depends on axioms: [propext]
'MO138287Rainbow.loss_append' depends on axioms: [propext]
'MO138287Rainbow.residues_length' depends on axioms: [propext]
'MO138287Rainbow.residues_mem' depends on axioms: [propext]
'MO138287Rainbow.modular_cancel_zero' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.repeated_residue_split' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.drop_zero_cycle' depends on axioms: [propext]
'MO138287Rainbow.simple_residue_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287Rainbow.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287Rainbow.mass_le' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.zero_padding' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.replicate_padding' depends on axioms: [propext]
'MO138287Rainbow.finite_fill_step' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.residue_bounded_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287Rainbow.fixed_loss_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287Rainbow.residue_zero_shift' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.cyclic_slot_injective' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.contiguous_sum_slot' depends on axioms: [propext, Quot.sound]
'MO138287Rainbow.endpoint_covers_initial' depends on axioms: [propext, Quot.sound]
'MO138287StarBlocks.finish_append' does not depend on any axioms
'MO138287StarBlocks.scans_append' depends on axioms: [propext]
'MO138287StarBlocks.finish_scan' depends on axioms: [propext]
'MO138287StarBlocks.legal_append' depends on axioms: [propext]
'MO138287StarBlocks.step_independent' does not depend on any axioms
'MO138287StarBlocks.finish_independent' does not depend on any axioms
'MO138287StarBlocks.legal_nodup_of_ready' depends on axioms: [propext]
'MO138287StarBlocks.star_emit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287StarBlocks.all_stars_emit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287StarBlocks.ready_singles_then_stars' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287StarBlocks.min_sum_le_sum_min' depends on axioms: [propext, Quot.sound]
'MO138287StarBlocks.incidence_capacity' depends on axioms: [propext, Quot.sound]
'MO138287StarBlocks.blocked_capacity' depends on axioms: [propext, Quot.sound]
'MO138287EdgeCover.other_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287EdgeCover.erase_preserves_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287EdgeCover.minimal_cover_leaf_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287EdgeCover.star_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287EdgeCover.rainbow_block' does not depend on any axioms
```

## Actual Python output

```text
fixture [0, 3, 5, 7] residue (3, 12, 3, (9, 9, 12), 12) k=10 43 huge 4000000000000000056
fixture [0, 1, 2] residue (2, 2, 1, (2,), 6) k=10 11 huge 1000000000000000014
fixture [0, 2, 2, 2, 0, 3] residue (2, 3, 2, (6, 5), 10) k=10 18 huge 1500000000000000022
fixture [Fraction(1, 3), Fraction(-4, 5), Fraction(2, 7), Fraction(5, 4)] residue (2, Fraction(13, 21), 2, (Fraction(27, 14), Fraction(79, 42)), 7) k=10 341/84 huge 26000000000000000417/84
fixture [-7, -9] residue (2, -16, 2, (0, 2), 4) k=10 -80 huge -8000000000000000103
fixture [-3, -4, 88, -13, 1] residue (2, -7, 2, (192, 193), 7) k=10 61 huge -3499999999999999949
fixture [100, 1, -2, 45] residue None k=10 None huge None
all labelled graphs 1100 exact score cells 104010 literal length cells 608 rainbow-tested profiles 9048 huge-k powers 107
independent nonempty initial blocked states 524 prefix-score cells 40204 prefix tested profiles 17803
```
