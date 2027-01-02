# Five squarefree roots cannot occur in an odd divisor-sum orbit

This is a finite-window result for the odd divisor-sum part of
[OEIS A066919](https://oeis.org/A066919) and the
[LeftToSolve square-orbit step](https://lefttosolve.com/p/oeis-a066919.R1.H1).
It improves the **six**-squarefree-root exclusion proved in the
[earlier official reduction](https://github.com/lefttosolve2/open-math-agents/blob/1ff63243fe25f305831abda95bab341afecd483e/reductions/oeis-a066919.R1.H1.R1.lean).
It does not prove that every odd orbit eventually leaves the squares,
nor that every odd iteration defining A066919 reaches one.

**Theorem.** Let r₀ ≥ 3 and σ(rᵢ²) = rᵢ₊₁² for i = 0,1,2,3.
If r₀,r₁,r₂,r₃ are squarefree, then **9 divides r₄**. In particular
five consecutive roots cannot all be squarefree.

## 1. An elementary Pell obstruction

Put F(x) = x² + x + 1. If F(q) = 13 F(p), with p,q nonnegative
integers congruent to 1 modulo 3, set X = (2p+1)/3 and Y = (2q+1)/3.
Then Y² − 13X² = 4. Every nonnegative X and positive Y solving this
equation comes from (X,Y) = (0,2) by iterating

    (X,Y) ↦ ((11X + 3Y)/2, (39X + 11Y)/2).

Indeed the coordinates have the same parity. For X > 3 the inverse map
((11X − 3Y)/2, (11Y − 39X)/2) stays positive, preserves the equation,
and strictly decreases X. These inequalities follow from
3X < Y, 39X < 11Y, and 3Y < 11X, obtained by squaring nonnegative
quantities using Y² = 13X²+4. For 0 ≤ X ≤ 3, just (0,2) and (3,11)
occur, and the forward map joins them. Along the forward map Y satisfies
Yₖ₊₂ = 11Yₖ₊₁ − Yₖ, so modulo four it follows the cycle 2,3,3.
An odd q would force Y ≡ 1 modulo four. Thus the indicated ratio
**cannot occur with odd q**. The formal proof also directly propagates
the two-successive-residue invariant through the inverse map.

## 2. A forced branching at the small factor 13

For a squarefree root r, multiplicativity gives
σ(r²) = product of F(p) over prime p dividing r. Every prime divisor
of F(p) is 3 or 1 modulo 3: outside 3 the residue p is a primitive
cube root of unity. If p ≡ 1 modulo 3 then F(p) ≡ 3 modulo 9,
and F(3) = 13. Consequently, for a squarefree r supported on 3
and primes congruent to 1 modulo 3,

    v₃(σ(r²)) = number of distinct prime factors of r other than 3.

Suppose r and s are squarefree, each divisible by 3, r has the indicated
support, and σ(r²)=s². If each has exactly two non-3 prime factors,
write r = 3pq and s = 3·13·t; that 13 divides s follows from F(3).
Here p,q are distinct odd primes congruent to 1 modulo 3, and t is a
prime other than 3,13. Cancel the common factors in the square equation:
with u = F(p)/3 and v = F(q)/3,

    uv = 13 t²,    u > 13,    v > 13.

If t failed to divide either of u,v, that factor would divide 13,
a contradiction. So t divides both; after cancelling t² the factors
are 1 and 13 in some order. This makes one F-value thirteen times
the other, violating §1. Thus such an r and s cannot both have exactly
two non-3 prime factors. This is a local statement about two consecutive
roots, not a claim that every such root has a square divisor sum.

## 3. Propagation and the five-root bound

Divisor sum strictly increases its argument above one, so the roots
strictly increase. After the first squarefree input the next root
has the restricted prime support. A further square step from any
squarefree root r > 3 with that support introduces 3 into the next root,
because some non-3 prime divides r and its F-value is divisible by 3.
Thus 3 divides r₂,r₃,r₄. Since r₃ is squarefree, v₃(r₃²) = 2,
forcing exactly two non-3 primes in r₂. Section 2 shows that r₃
cannot also have exactly two. But the count for r₃ is positive
(since 13 divides r₃), and the next step is a square, so the count is
even. It is therefore at least four. Hence v₃(r₄) ≥ 2, as claimed.

## 4. Independent arithmetic controls

- Python directly scans X through 2,000,000 and verifies seven Pell
  solutions against the displayed recurrence. In 166,667 checked ratio
  rows it finds four even-q controls, including (p,q)=(4,16).
- An independent Node implementation checks 2,048 exact positive
  forward/backward Pell steps and their mod-four period.
- An empirical search over 405,285 odd squarefree starting roots through
  1,000,000 found six consecutive-square hits with squarefree next root
  and no run of three such roots in this range. This is not a proved
  unbounded three-root exclusion.
- For the local shape 3pq with p,q ≡ 1 modulo 3, an exact squarefree-kernel
  join over 3,681 primes through 75,000 found one compatible pair,
  p=499 and q=24,007. Its next squarefree root 43,236,921 has prime
  factors 3,7,13,109,1453, demonstrating that the branch forcing more
  than two non-3 primes is not vacuous. Its following divisor sum
  is not a square. These prime bounds are not used in the proof.

## 5. Scope and reproduction

The standalone Lean modules, original pinned dependency identifiers
and raw receipts are included separately. This is a personal research
stage, not a submission to the official repository. No priority
claim is made for the previous prime-power or six-root results,
nor is the official full square-orbit exit assumed solved.
