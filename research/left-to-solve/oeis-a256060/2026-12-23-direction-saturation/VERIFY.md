# Reproduction and scope

Use Lean 4.33.1 (release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6)
and Python 3 standard library only:

    lean --stdin --threads=1 --trust=0 -DwarningAsError=true < Core.lean > fresh-lean.log
    python -I -B replay.py > fresh-replay.log
    cmp LEAN.log fresh-lean.log
    cmp REPLAY.log fresh-replay.log
    sha256sum -c SHA256SUMS

Strict Lean prints 15 auxiliary arithmetic audits, standard axioms only
(propext, Classical.choice, Quot.sound) or none. No sorry, extra axiom,
external packages, or native_decide. This is not a formalization of the
full asymptotic theorem or an official checker pass.

The replay exercises 77763 signed-closure fixtures, and exactly constructs
six convex polygons from 24404 catalogue directions, retaining 24348.
Independent monotone chain verifies every vertex and exact boundary
order; shoelace areas are exact. Scaled integer square-root bounds and
a rational lower bound for pi give lower bounds for the ratio of the
constructed twice-area to the exact isoperimetric cap S(R)^2/(2*pi).
The radius-100 witness has 9534 sides and twice-area 92890613620, at
least 99.7422264% of the cap. It is not claimed to be optimal.
