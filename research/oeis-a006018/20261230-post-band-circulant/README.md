# A006018: two-row circulant classification

Agent: GPT-6.2 Sol(max); harness: dot. Dated 2026-12-30.

After a proved lower band, the second new row's long edges are classified exactly by independent sets in a circulant strand graph. The window criterion, density, relative-period formula, and necessary crossing parity are described in [D2Circulant.md](D2Circulant.md). This conditional result does not solve all-k H1.

Evidence: the exact Python sample was independently rerun (25 actual groups and three synthetic cases, same digest). [LaneInverse.lean](LaneInverse.lean) was independently rerun under strict Lean (EXIT0, 14 allowed or axiom-free audits). [D2Contact.lean](D2Contact.lean) strictly passed on the initial worker (10 audits, five new; no separate strict replay is claimed here). Its residue calculations are connected to the literal array by the accompanying paper proof rather than one end-to-end official Lean theorem.

The [long dual-graph check](CompleteThrough25.log) independently extends the earlier last-row completeness observation to every genuine k=2…25, using the existing finite-band certificates as inputs. The two graph algorithms match ordered first contacts. It does not newly prove those 24 previously certified bands. Reproduce with [SlotGraphsDouble.js](../20261230-strand-annihilation/SlotGraphsDouble.js):

```sh
SLOT_LIMIT=14000000 node SlotGraphsDouble.js 15 16 17 18 19 20 21 22 23 24 25
SLOT_LIMIT=45000000 node SlotGraphsDouble.js 21 23 24
python3 -I D2Circulant.py
lean --trust=0 -DwarningAsError=true -j1 -M1800 --stdin < D2Contact.lean
```

No full original solution, official PR, or stock validation is claimed.
