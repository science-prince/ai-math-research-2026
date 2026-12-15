# MO 118128 • Eventual rational-floor columns

**Mathematical reading.** For a positive rational r, write the ordinary continued-fraction digits of exp(r) in rows of some fixed width, ignoring any finite prefix. Suppose that in each column, from some row onward, the digit is the floor of a rational function of the row index with rational coefficients. Then **2/r must be an integer**.

For example, this rules out such a description for exp(3) under the intended real interpretation. It does **not** bound any individual digit, prove unbounded digits or classify arbitrary nonperiodic digit sequences.

**Scope of the Lean result.** [EventualCore.lean](EventualCore.lean) proves the abstract theorem `Mirror59.Pencil.PolyCF.eventualFloorNecessity` (line 7780) under the exact interfaces below. Its only import is Lean Init. No Mathlib specialization, official Left to Solve verification, submission, novelty or acceptance is claimed. This is an independent research addendum motivated by [MO 118128](https://mathoverflow.net/questions/118128/quasi-periodic-continued-fractions-and-powers-of-e-tanh-tan), not a new official target or a replacement for the registered affine case.

## Precise digit hypothesis

Let a(j) be the j-th digit **starting with a(0), the integer part**. For some p>0 and offset o≥0, write
`fᵢ(n) = a(o + np + i)`, with n=0,1,… and i=0,…,p−1. Equality is to a present digit of the ordinary Option stream, at every such position. For each i independently there must be Pᵢ,Qᵢ in ℚ[X] and tᵢ≥0 such that

> For every natural n≥tᵢ, Qᵢ(n)≠0 and fᵢ(n)=⌊Pᵢ(n)/Qᵢ(n)⌋.

The leading coefficients can have either sign, Qᵢ can be negative, the degrees are unrestricted, and tᵢ can vary by column. The rational functions are not required to give integers. No formula is asserted at earlier indices, where poles are allowed. The actual digits there must still exist. The floor means the greatest integer at most the quotient, not truncation toward zero. Lean uses `Rat.floor` with an explicit nonvanishing premise, so the convention that division by zero is a total operation plays no role.

See `QPoly` (line 7684), the Horner recursion with **rational** coefficients, and `EventuallyFloor` (7691). The order of quantifiers matters: functions and thresholds can vary across columns, but not from row to row. The conclusion is `∃ k : Int, 2/r = (k:Rat)`.

## Exact analytic and continued-fraction inputs

* R is a commutative ring with a compatible linear order and decidable equality (the displayed Lean Grind and Std classes). For every t>0 some natural multiple of t exceeds 2 (`Large`, line 6123). A function inv must satisfy inv(t)>0 and inv(t)t=1 whenever t>0.
* A map from Rat to R preserves natural-number casts, multiplication and strict positivity. E:R→R satisfies E(y)>1 for y>0, E(y+y)=E(y)E(y) and `Ordinary y (E y)` for every y. The latter (line 6678) requires w(0)=1, (w(n+1)−w(n)) × (n+1)! = y^(n+1), and, for every ε>0, eventually −ε≤w(n)−E(y)≤ε.
* A state space S has functions cut:R→S, g:S→Int, f:S→R. For every y, g(cut y)+f(cut y)=y after the integer cast, 0≤f(cut y)<1, and y>1 implies g(cut y)≥1. At index 0 the stream is some(cut y). The successor is absent if already absent or if the fractional part is zero; otherwise it is some(cut(inv(f(previous)))). Digits are obtained by reading g. There is no independent hypothesis of irrationality, growth, special Padé approximants, or leading signs.

[PROOF.md](PROOF.md) explains the argument, a floor example, file locations and the limits of the numerical tests.

## Independent local check

Put Lean 4.33.1 (`lean` and `leanchecker`) and Python 3.9+ on PATH. From this directory run:

```sh
python3 -I -B verify.py
```

The verifier checks the included SHA-256 manifest, compiles the source with warnings treated as errors in an empty temporary directory, checks the printed axiom sets of eight named results, replays the kernel with `leanchecker -v --fresh`, and reproduces the separate finite arithmetic diagnostic. It requires no third-party Python packages, network access, project cache, or files outside the archive other than the installed tools. The original clean run is in [EventualCore-fresh.log](EventualCore-fresh.log). A successful replay is **not** an official OMA or Mathlib verdict.

