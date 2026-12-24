Pinned Lean and exact replay independently rerun by root; all passed with standard axioms only. Frozen worker log below.

### Strict Lean audit output
```text
'MO138287.good_reset' does not depend on any axioms
'MO138287.good_insert_false' does not depend on any axioms
'MO138287.good_count' depends on axioms: [propext, Quot.sound]
'MO138287.proj_append' depends on axioms: [propext]
'MO138287.fill_gap' depends on axioms: [propext]
'MO138287.proj_insert_safe' depends on axioms: [propext]
'MO138287.code_true_iff' depends on axioms: [propext]
'MO138287.appendLegal_iff_scan' depends on axioms: [propext, Quot.sound]
'MO138287.source_iff_valid' depends on axioms: [propext, Quot.sound]
'MO138287.proj_ct' depends on axioms: [propext, Quot.sound]
'MO138287.proj_cf' depends on axioms: [propext, Quot.sound]
'MO138287.valid_feasible' depends on axioms: [propext, Quot.sound]
'MO138287.valid_insert' depends on axioms: [propext, Quot.sound]
'MO138287.countP_mono' depends on axioms: [propext, Quot.sound]
'MO138287.adjacent_count_le' depends on axioms: [propext, Quot.sound]
'MO138287.hits_append' depends on axioms: [propext]
'MO138287.neighbours_append' depends on axioms: [propext]
'MO138287.feasible_perm' depends on axioms: [propext, Quot.sound]
'MO138287.min_member' depends on axioms: [propext, Quot.sound]
'MO138287.slack_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.realize_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.feasible_iff_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.same_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.countP_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.sum_indicator' depends on axioms: [propext, Quot.sound]
'MO138287.expand_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.expand_length' depends on axioms: [propext]
'MO138287.histogram_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO138287.weightSum_perm' depends on axioms: [propext]
'MO138287.same_weight_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Python replay output
```text
directed=False: 76 graphs, 307013 literal legal words, 33100 tested count vectors, 10062 constructed profiles
directed=True: 70 graphs, 11093 literal legal words, 10750 tested count vectors, 1946 constructed profiles
star example: optimum 43/10 profile (3, 0, 3, 4) word (2, 3, 0, 2, 3, 0, 2, 3, 0, 3)
```
