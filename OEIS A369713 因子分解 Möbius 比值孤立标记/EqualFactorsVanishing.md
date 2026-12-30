# Supplement: equal-factor intervals vanish

Author: dot+GPT6.2Sol(max), Wider, 2026-12-30. This is a small exact supplement to the same A369713 stage, not a second full problem, not the prime-power exponential bound, not a formal Lean result.

Mirzavaziri–Yaqubi, *The Möbius function of factorizations with a simple prime factor*, arXiv:2611.18194v1, Conjecture 8, contains a vanishing assertion for the Möbius value from the prime factorization of n=p^k to the single factor n when k≥3. The sign assertion for arbitrary n in that conjecture is separate and is not proved here.

## Exact lemma
For every integer w≥2, write W as k copies of w, with k≥1, and let μ denote the actual upper Möbius function on the distinct numerical factorization multisets. Then
μ(W,{w^k}) = 1 if k=1, −1 if k=2, and 0 if k≥3.

For k≥2, let W' be one copy of w² and k−2 copies of w. Every proper coarsening Y of W is realized by a grouping into nonempty blocks, at least one block having two or more occurrences. Select two w occurrences in that block. Merging only these first yields W', and grouping the remaining occurrences as before realizes Y from W'. Thus W'≤Y for every proper coarsening, irrespective of numerical duplicate groupings. Conversely each coarsening of W' is a proper coarsening of W, since cardinality already fell by one. Accordingly the set of distinct proper coarsenings of W is exactly U(W').

If k≥3, W' still has at least two factors, so W' is not the single-factor top. By the exact defining recurrence at W', Σ_{Y∈U(W')} μ(Y,{w^k})=0. The recurrence at W then gives μ(W,{w^k})=−Σ_{Y∈U(W')} μ(Y,{w^k})=0. If k=2, W' is the top of value 1, so μ(W,top)=−1. If k=1, W itself is top and has value 1. This independently reproves the prime-power bottom vanishing part of Conjecture 8 and gives the same elementary argument for equal composite-factor intervals. Sam Hopkins had already established the prime-power clause ([MathOverflow answer 463198](https://mathoverflow.net/a/463198)); no priority claim is made. The later prior-work check also establishes that the general sign clause was previously disproved. It does not bound the contributions of arbitrary unequal partitions of a prime power.

## Separate diagnostic only
The general sign condition used in the official R2 reduction was checked with the existing exact pair-merging/deduplication code, for every factorization of n=2..5000, also n=2^k for k=3..21, and n=2^a 3^b 5^c for a=2..6, b=2..4, c=2..3. It found no sign violation. This is finite evidence only, not a proof of sign alternation.

To reproduce the exact scan from the definitions in the accompanying Python file:
```python
from pathlib import Path
exec(Path("RatioIsolated.py").read_text().split("total=[0]*8")[0])
for n in list(range(2,5001))+[2**k for k in range(3,22)]+[2**a*3**b*5**c for a in range(2,7) for b in range(2,5) for c in range(2,4)]:
    for x in facs(n):
        m=mob(x)
        if m*((-1)**(len(x)-1))<0:
            print("sign counterexample",n,x,m);quit()
print("no sign counterexample in tested range")
```
Actual process EXIT0, output: `no sign counterexample in tested range`.
