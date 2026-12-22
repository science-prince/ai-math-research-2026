# Reproduction and verification boundary

Run bash replay.sh <absolute path to pinned Lean 4.33.1>.
The manifest freezes all files other than itself. The wrapper compares
actual Lean/Python output against the logs. Lean ran with trust 0,
one thread, fatal warnings, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
All 33 printed audits passed, axiom dependencies at most the standard
trio. This covers the e_2 and e_3 shift identities, strict and weak
interlacer endpoint signs, gap-square and d bounds, crossover/monotonic
algebra, parity obstruction and unique centered integer profile,
family identities and pure difference recurrence. It does not prove
analytic generating-function transfer or the all-width theorem in Lean.
The operator identity and discrete sign-lifting lemma are symbolic.

Independent exact stdlib Python executed:
- 2,100 symbolic-in-t coefficient interpolation integrals and 2,100
  independent monomial shift/ratio checks.
- 207,259 positive-d profiles through width 80, alongside 1,283
  discrete first/second moment pairs via a separate enumeration.
- Complete integer root-interval scans for width at most 29 at
  15 exponents (7--20 and 25): 3,362 offset profiles and 3,558,813
  integer opportunities, no collision. Proof (3) supplies the range
  reduction; the per-opportunity check is independent exact integer
  exponentiation. The census is not Lean formalized.
- 6,720 exact adjacent sign comparisons for the credited family
  and 36 additional rational root brackets about the asymptotic center.

No official checker ran and none of the full canonical targets
are claimed. The mathematical argument in PROOF.md is the proof of
the all-width estimates and real-translation characterization.
