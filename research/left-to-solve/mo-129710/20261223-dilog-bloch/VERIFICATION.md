# Reproduction

Run from this folder with the pinned Lean binary:

    bash replay.sh /absolute/path/to/lean-4.33.1-linux/bin/lean

The replay checks all frozen file hashes and runs Lean with trust=0, one thread, fatal warnings, and all 12 declarations audited. Nine are axiom-free; the other three use only the standard propext, Quot.sound and (the commutator) Classical.choice. The coefficient algebra verifies the exact rationalization, disjoint simple divisor lists and opposite root-of-unity values. The abstract wedge, central commutator and homogeneous sign identities are also checked. It does not formalize complex analysis, integration, regulator theory, final non-elementarity or the original theorem.

The standard-library Python replay uses a separately implemented complex quadratic field over exact fractions. It checks both rational parametrizations on 573 exact samples, 9,168 cross-ratios, eight opposite values and a separately enumerated 87,720 elements of reduced monodromy groups across 17 finite quotients. It checks 2,042 eligible cyclotomic orders (prior scope), 127,556 reduced fractions and 243 exact cosine sectors using Machin/alternating Taylor bounds. Finite checks support, but do not replace, the full paper proofs.
