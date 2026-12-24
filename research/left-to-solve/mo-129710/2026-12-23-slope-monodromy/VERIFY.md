# Reproduce this personal paper stage

Lean kernel used: Lean 4.33.1 release, commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Run:

    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean
    python3 -I -B replay.py
    sha256sum -c SHA256SUMS

All 14 printed Lean audits used only propext, Quot.sound, and for
some theorems Classical.choice. No sorry, extra axioms or native_decide.
The file proves the general primitive-residue statements and the exact
closed-window exceptions, the integer-index branch cut, local affine
squaring/inversion/commutator algebra, pole-direction independence in a
numerical model, and the rational Möbius inequalities. It does not
formalize complex analytic continuation, Baker or Matveev, or the
original integral.

Independent exact Python fixtures use only the standard library.
They verify 4,096 primitive orders by enumeration; 127,556 reduced
fractions; 8,128 rational Möbius and curvature cancellations; 282
monodromy fixtures with 2,522 independent test translations and 274
simultaneous branch/pole incidences; and 16,614 off-grid interpolation
weights and 2,808 random exact polynomial-derivative identities.
They are validation of arithmetic pieces, not a substitute for
the paper argument or an actual official Lean checker.
