Independent root audit: concentration and weighted proof checked in paper; stock Lean 4.33.1 --trust=0 checked the two auxiliary modules, not the unrestricted graph theorem. Python exact replay agreed. No upstream proof submission for this restricted result.

```text
'R72SignedEnergy.compatible_card' depends on axioms: [propext, choice, Quot.sound]
'R72SignedEnergy.occupancy_double_count' depends on axioms: [propext, choice, Quot.sound]
'R72SignedEnergy.average_occupancy_weight' depends on axioms: [propext, choice, Quot.sound]
'R72SignedEnergy.from_good_cuts' depends on axioms: [propext, choice, Quot.sound]
'R72Occupancy.noHit_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'R72Occupancy.occupied_at_least_half' depends on axioms: [propext, Classical.choice, Quot.sound]
general labelled exact layouts 45 productive orientation tables 1525
one block literal vs Stirling 2 10
one block literal vs Stirling 4 1710
row-only complete-component example 256 128 row energy 1/64 column energy 1/4 column violation factor 16
row-only exact exponent floor(log2(#IT/d^n)) 172 paper guarantee exponent 121 floor expected occupied under a cut 165
332bf9af23d40667f53989a498012a564ea2b5d60e4699074d4d10e9d79d7b2b  Counting.lean
44a840f91284908b112323b6093bfb4784dd692fbe296427d8769ed1c1e126c0  Occupancy.lean
ebf1e9093bfdbc39eb29bf2ff2dbd8b52cb3dfaf49e32bc015bf212253d1aa60  verify.py
e327c140e9eacb4c2b212cee207131d68375743a1ede3167b7e6bd90bfee41b8  PROOF.md
```
