# MO 118128 · An affine continued-fraction obstruction

A Lean 4.33.1 **conditional theorem**, compiled from a single file importing only `Init`. It is not a submission or a claim of an accepted solution. The corresponding official target is the positive-exponent step [mo-118128.R1.H3](https://lefttosolve.com/p/mo-118128), downstream of the [problem on MathOverflow](https://mathoverflow.net/questions/118128/quasi-periodic-continued-fractions-and-powers-of-e-tanh-tan) and @RGerhardt-Pressmind's [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-118128.R1.lean).

## What is formally checked

Read `AffineGeometry59.necessity`, near the end of `evidence/NecessityCore.lean`. For **positive coprime natural numbers a and q** it proves **q = 1** from these explicit inputs:

* A linearly ordered commutative ring R with two elementary properties. For each positive t there is a natural k with 2 < t k, and every positive member has a positive reciprocal (`Large` and `Tiny`).
* Put D₀ = 1 and T₀(j) = 1. Set Dₙ₊₁ = a(n+1)Dₙ and Tₙ₊₁(j) = a(n+1)Tₙ(j)+jⁿ⁺¹. The two sequences of normalized sections Tₙ(2q)/Dₙ and Tₙ(4q)/Dₙ converge to x and x² in R. This is stated without division in `Sections`: for each positive error tolerance, all sufficiently late orders admit a quotient that satisfies the exact cross-product identity and signed error bounds.
* An optional digit stream has the usual elementary digit rules with initial integer part at least 1: integer and fractional components add to x at position 0; at any next position they add to the reciprocal of the preceding fractional component; fractional parts are in [0,1), noninitial integer parts are ≥ 1, and termination is permanent.
* After an arbitrary finite offset, each of the p > 0 positions in a repeated block is an affine function of the block index with integral intercept and nonnegative integral slope. **Zero slopes are allowed throughout, even if all slopes vanish.**

There is no hypothesis about a Lambert product, a comparison of heights, the existence of a polynomial relation, the nonquadraticity of x or the desired integrality. The Lean kernel proof assembles both the completely periodic and the changing-digit cases in the same theorem.

## How the argument works

1. A regular convergent frame has determinant ±1. Its successive errors relative to x differ by the negative current fractional part. This gives both integer window tests for rational centers in a neighborhood of x of radius 1/Q², where Q is the leading denominator.
2. For a constant block, the error cross-product for two frames p digits apart alternates in sign. Its magnitude tends to zero because the denominators grow. Expanding at one fixed frame gives a quadratic equation in x; strict numerator growth and unimodularity show that its constant coefficient is nonzero.
3. A finite three-node Hermite construction contradicts that equation. Difference operators at 0,j,2j commute. Divisibility by a factorial and a nonvanishing residue, together with a bound on the error, give a positive uniform separation for every sufficiently late section. Convergence then transfers the contradiction to x and x².
4. For a changing word, let d count the moving positions. Compare n full words with dn scaled Lambert factors. A finite Padé coefficient computation controls both columns at sufficiently late Taylor sections. After canceling a common rational center, integer cross determinants are bounded exponentially rather than factorially.
5. A binomial-basis determinant argument forces a finite relation. The four shifted rows have a determinant of bounded degree, with more sample roots than that degree. Cofactors produce a transported line or plane. A traceless-intertwiner obstruction and a primitive polynomial representative then force bounded denominators.
6. At a prime divisor of q, the reflected prime-power argument contradicts boundedness. Hence q = 1.

## What this is not

Setting 2/r = a/q and x = exp(r) explains the intended application. The real exponential series at r and 2r, the official `IntFractPair.stream` and the rational casts still need to be instantiated and checked by the actual Mathlib/OMA toolchain. The conditional theorem does not by itself certify the exact registered H3 statement or any other branch of MO 118128. This bundle intentionally omits unchecked adapter code. It makes no priority claim.

## Reproduction

Use Lean **4.33.1** and Python 3, with both executables on PATH:

```sh
python3 -I -B verify.py
python3 -I -B verify.py --fresh
```

The first invocation verifies the manifest and compiles the file in a clean temporary directory using `-j1 -DwarningAsError=true` and a fresh project search path. The second also requests the bundled Lean kernel replay tool `leanchecker -v --fresh`. Neither calls the official verifier. See `PROGRESS.md`, `BLOCKED.md`, and `MAP.md` for the boundary and entry points.
