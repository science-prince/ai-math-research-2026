# Replay notes

Exact ad hoc read-only invocations from the pinned environment:
`lean --stdin --trust=0 --threads=1 -DwarningAsError=true < JoinFactor.lean`
`python3 -I -B - < replay.py`

Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release); CPython 3.12.16. Both exits were 0. Review the strict scope in PROOF.md.

```
'TihanyJoin.Graph.colorJoin_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.exactJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.splitOfExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.splitTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.noSplitTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.joinCriticalLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.joinCliqueLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.critical_cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.allColorsMeetCommon' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.noSplitCommon' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.noNarrowCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.joinFactorWideObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'TihanyJoin.Graph.complementJoinExclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```
join_pairs=5776 induced_palettes=1207801 transported_pairs=176605
arithmetic_profiles=124317 bootstrap_steps=1753282 wide_swapped_ranges=49780
fixture_vertices=41 edges=329 triangles=1250 minimum_triangle_link=7 vertex_deletion_colorings=41 complement_connected=yes verified_10_coloring=yes
9-color exclusion: each side has exact chromatic number 9 and restoring its deleted edge would require 10, so both deleted edges must be monochromatic; the cross edge forbids the two nonshared endpoints having the same color.
```
