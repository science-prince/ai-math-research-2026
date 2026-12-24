Pinned Lean and exact replay independently rerun by root; all passed with standard axioms only. Frozen worker log below.

### Strict Lean log (exit 0)

```text
'CrossCoordinate.close_left' does not depend on any axioms
'CrossCoordinate.close_right' does not depend on any axioms
'CrossCoordinate.compare_close' does not depend on any axioms
'CrossCoordinate.factors_trans' does not depend on any axioms
'CrossCoordinate.five_level_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.test5_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.trans_iff_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.test5_equiv_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.factors_no_self' depends on axioms: [propext, Quot.sound]
'CrossCoordinate.strict_order_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.missing_edge_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.distinct_saturations_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.sharp_enough_four' depends on axioms: [propext, Quot.sound]
'CrossCoordinate.sharp_five_failure' depends on axioms: [propext]
'CrossCoordinate.closed_close' does not depend on any axioms
'CrossCoordinate.cut_is_closed' does not depend on any axioms
'CrossCoordinate.cut_factors_iff' depends on axioms: [propext, Quot.sound]
'CrossCoordinate.cut_trans_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.nat_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.sorted_suffix_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrossCoordinate.cut_injective' depends on axioms: [propext, Quot.sound]
'CrossCoordinate.cut_image_test' does not depend on any axioms
```

### Python replay log (exit 0)

```text
direct discrete 1 distinct 2 strict 1
direct sorted 1 distinct 2 strict 1
direct discrete 2 distinct 16 strict 12
direct sorted 2 distinct 6 strict 4
direct discrete 3 distinct 512 strict 332
direct sorted 3 distinct 20 strict 13
direct relation fixtures 1188 including diamond preorder; four/five sharpness passed
sorted n 0 maps incl empty 1 strict 0 by peaks (1,)
sorted n 1 maps incl empty 2 strict 1 by peaks (1, 1)
sorted n 2 maps incl empty 5 strict 4 by peaks (1, 3, 1)
sorted n 3 maps incl empty 14 strict 13 by peaks (1, 6, 6, 1)
sorted n 4 maps incl empty 42 strict 41 by peaks (1, 10, 20, 10, 1)
sorted n 5 maps incl empty 132 strict 131 by peaks (1, 15, 50, 50, 15, 1)
sorted n 6 maps incl empty 429 strict 428 by peaks (1, 21, 105, 175, 105, 21, 1)
sorted n 7 maps incl empty 1430 strict 1429 by peaks (1, 28, 196, 490, 490, 196, 28, 1)
sorted n 8 maps incl empty 4862 strict 4861 by peaks (1, 36, 336, 1176, 1764, 1176, 336, 36, 1)
sorted n 9 maps incl empty 16796 strict 16795 by peaks (1, 45, 540, 2520, 5292, 5292, 2520, 540, 45, 1)
sorted n 10 maps incl empty 58786 strict 58785 by peaks (1, 55, 825, 4950, 13860, 19404, 13860, 4950, 825, 55, 1)
threshold candidates 250953 valid maps bijectively checked 82499
```
