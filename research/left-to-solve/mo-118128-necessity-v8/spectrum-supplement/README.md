# MO 118128 • slope-spectrum supplement

**Checked here:** a self-contained Lean 4.33.1 theorem about an abstract factorial-sum and ordinary-digit interface. **Not checked here:** the Mathlib specialization to the actual real number and continued-fraction API. This is research evidence, not an official Left to Solve submission, a full proof of the four-part problem, or a claim of priority.

The object is a regular continued fraction with an eventually affine digit pattern, motivated by rational multiples of the number e. The surprising consequence is that **(largest constant digit + 1) × least positive slope = 4 × number of moving positions** in every affine period, not just a shortest one. The stronger statement and its derivation are in [SPECTRUM.md](SPECTRUM.md). This is a separate extension: it does not depend on an earlier exponent-necessity argument or on any code outside this directory.

## Exact mathematical scope

The endpoint is `SignedTransport59.Layout.universalSpectrum` at line 2590 of [SpectralCore.lean](SpectralCore.lean). Its assumptions, with all auxiliary interfaces expanded, are:

1. A commutative ring R with a compatible linear order (the Lean Init Grind and Std classes displayed in the theorem). Every positive element x has a positive inverse y satisfying yx=1. See `Tiny`, line 1647. Neither completeness nor a preselected exponential function is an input.
2. A sequence w of strictly positive elements of R with w(0)=1 and (n+1)w(n+1)=w(n) for every natural n. Its partial sums from index 0 **through** n converge to x: for every positive ε, eventually −ε≤sum−x≤ε. See `scales`, `partialSum`, `Limit`, lines 1558, 1584, 1644. Convergence is assumed; the transformation of that sum into suitable positive tails is proved.
3. Positive coprime natural numbers u,v.
4. A sequence S from the natural numbers to optional integers, and a family F(n) of relations on pairs of ring elements. Initially F(0) holds at (2ux,2v). For **every** n, integer q and pair (X,Y) with 0<Y<X, if F(n) holds at (qX+Y,X), then S(n) is the integer q and F(n+1) holds at (X,Y). This is `Reads` at line 2185 together with `Good` at 2132 and `actDig` at 2092. There is no assumption of a digit layout, nontermination, a proposed slope, or any kind of eventual periodicity.

The conclusion constructs an L>0 satisfying `Fingerprint` (lines 2546–2556) for S. An affine witness of length q>0 consists of integer bases b(i), **nonnegative integral** slopes g(i), and an offset such that at index offset+tq+i the digit exists and equals b(i)+t g(i) for every natural t and 0≤i<q. See `Pattern` and `Given`, lines 1162–1166. A length is admissible exactly when it is a positive multiple of L. Additional fields give the normalized slope law, moving count, sharp constant bound and a joint cyclic extremizer. `tally g q` counts the nonzero g(i) over one block; `period (u*v)` counts moving slots in the shortest block and is **not** the digit length L. The displayed invariant uses the sharpness and count fields together; no extra minimum or maximum axiom is involved.

**Intended real interpretation, not a replayed Mathlib adapter.** Over the reals take w(n)=1/n!, x=e and S the regular continued-fraction digit stream of ue/v. Let F(n) at (A,B) mean the nth complete quotient y exists and yB=A. The elementary identity yX=qX+Y with 0<Y<X implies floor(y)=q and the next quotient is X/Y. This explains the interface and the choice of the doubled initial pair. This folder does not import Mathlib or verify its API for that interpretation.

## Replay

Use an unmodified Lean 4.33.1 distribution with both `lean` and `leanchecker` on PATH, and Python 3.10+ with only its standard library. Run from this folder:

```sh
python3 -I -B verify.py
```

The script checks SHA-256 of the shipped files, compiles the single Init-only source in an empty temporary directory with warnings as errors, checks the five printed axiom sets, runs the independent `leanchecker -v --fresh` replay, and reruns the exact-integer diagnostic. No network, Lake project, or precompiled project dependencies are needed. The original [fresh log](SpectralCore-fresh.log) and [finite diagnostic](audit_spectrum.log) are included. Timings vary. The manifest detects accidental changes; it is not an independent signature of authorship or an official verifier receipt.

The finite diagnostic brackets e between rational endpoints and keeps only digits forced at both endpoints. It independently searches each **finite** suffix for the first affine fit with at least 15 blocks and checks the inferred fingerprint at the observed phases. It cannot prove an infinite tail, establish that the inferred shortest length is globally minimal, verify the real-number adapter, or rule out failures outside the search. See [audit_spectrum.py](audit_spectrum.py).

## Provenance

- [Mathematical question, MO 118128](https://mathoverflow.net/questions/118128/)
- [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-118128.lean), inspected Git blob `cdfcc84dbf62c531b6e3311831177dd588ead81e`.
- [R1 decomposition by @RGerhardt-Pressmind](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-118128.R1.lean), inspected blob `7994fbfb981ff327e8ecb6777a50a2c31d65afe9`. H4 motivates the rational-multiple setup. Neither linked Lean file is imported or needed in the replay. These upstream links may change over time.

