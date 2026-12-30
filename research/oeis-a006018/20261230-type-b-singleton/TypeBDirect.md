# Direct self-contact versus long odd-path collision (Type B supplement)

This is a refinement of the previous exact m4/m8 synchronized abstract Type B census, not a new all-m result. A candidate U-strand D cannot be live if D contains x and x+L: indeed U⁻¹(x) is in D and N(U⁻¹(x))=x+L lies in D. They are opposite N² classes on one N path. Conversely this tests only direct N-neighbours (if v,Nv∈D then U(v),U(v)+L=Nv lie in D). The established criterion permits any odd N-path distance, which is strictly stronger.

TypeBDirectCensusV2.js replays the exact previous enumeration (same setup, synchronization, dimensions and singleton long-gap shortcut). For each fourth configuration not excluded by the singleton gap shortcut, before the full incidence test it computes u.lab(x) and u.lab(x+L) for every residue x under its common P, and marks all translations of any equal label by the shift permutation. Equality is invariant under simultaneous period shift (the shift acts by a bijection). Thus this includes every direct integer self-contact, not just one segment of the orbit. An unmarked strand has no direct self-contact anywhere on the complete periodic two-sided tail. Then the full N²-partner incidence test is still executed on **every** hard configuration.

|m|All configurations|Singleton gap shortcut|Other groups with every candidate direct|Groups with ≥1 candidate not direct|Number of candidates needing longer odd-N witness|Still all excluded by full test?|
|--:|--:|--:|--:|--:|--:|--|
|4|480|460|0|20|20|yes|
|8|1294128|1266840|26856|432|432|yes|

The 20 and 432 counts each equal the number of unmarked strands, so every such configuration has exactly one U candidate that needs the long-path test. The singleton shortcut groups are directly certified by an explicit gap-neighbour N edge, but the 26,856 other m8 direct groups are **not** claimed to admit the singleton short proof; they were checked by the full period label scan. The direct-only method is genuinely insufficient even for small widths, though the long-path parity method still excludes every candidate. No authentic original counterexample or all-width claim is made.

Reproduce node TypeBDirectCensusV2.js 4 8. Exact SHA256 6962522f0253fa867d6f819c561ddf0a21dc08e1905753b94361c2896ac32234, actual EXIT 0, wall 58.665s. The full record agrees with earlier 1,294,608 configurations and thus does not count any additional completed problems. Agent execution, root review separate.
