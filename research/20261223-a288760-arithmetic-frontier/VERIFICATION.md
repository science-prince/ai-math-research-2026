# Verification and limitations

Run bash replay.sh <absolute path to Lean 4.33.1>. The script checks
the manifest and exact pinned release commit, then runs Lean on stdin
with trust 0, warnings fatal and one worker, followed by isolated
Python. The outputs match the frozen logs byte for byte. The
actual strict run had 32 audited declarations depending only on
the standard Lean axioms or none. It formalizes raw operation
bounds, denominator cancellation and threshold products, power-of-two
recursion and coprimality, stripping powers of two from odd
divisibility, integer comparisons for the minimum, and the layer-three
pair recursion and shells. The all-layer simultaneous induction and its
claims about rational sets remain paper mathematics; the standalone
source is not the OMA verifier target.

The independent Python replay generates exactly the same entire sets
through layer five by Fraction arithmetic and manual gcd-pair
normalization. It then checks 377,668 candidate shell operations on
layer six under provably necessary raw bounds, exact min/max numerical
fringes (115 tiny and 431 large candidate pair operations), and the
explicit largest odd-denominator witness. No file includes the
whole sixth layer, and no cardinality claim is submitted.
