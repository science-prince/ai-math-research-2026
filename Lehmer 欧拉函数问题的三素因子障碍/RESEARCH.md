# Lehmer totient: the three-prime obstruction

## Exact scope / 精确范围

For all natural primes p, q, r, including repetitions,

    NOT (totient (p*q*r) divides p*q*r - 1).

This is an independent subtheorem of `LehmerTotient.lehmer_totient`, a
`find a proof` problem on lefttosolve.com. The source asks whether a composite
Lehmer number exists. We do not prove or disprove that unrestricted statement.
The result is classical mathematics, independently formalized here, not a new
number-theoretic discovery and not a claim of first formalization.

这是原问题真正需要的一个完整排除条件：三个素数的乘积，不论是否重复，均不可能是
Lehmer 反例。没有把这一子定理冒称为主猜想的解答。这里不另行声称已形式化“至少四个
不同素因子”的完整接口；后者还需要将一般整数与其素因子分解连接。

## Independent argument / 独立推导

Assume N=pqr and phi(N) divides N-1.

1. A prime cannot divide both N and phi(N), since it would divide 1.
   If s² divides N, then phi(s²)=s(s-1) divides phi(N), a contradiction.
   Thus p,q,r are distinct. Since N>2, phi(N) is even; hence N is odd.
2. Sort the three primes, so 3 <= p < q < r. Multiplicativity gives
   T=phi(N)=(p-1)(q-1)(r-1). N is composite, so phi(N) != N-1.
   The positive integral quotient (N-1)/T is therefore at least 2:
   2T <= N-1.
3. If p>=5, write p=5+a, q=5+b, r=5+c with a,b,c>=0. Then

       2T-N+1 = 4 + 7(a+b+c) + 3(ab+ac+bc) + abc > 0,

   contradicting the bound. Primality now forces p=3.
4. If q>=7, r>=8. Write q=7+b, r=8+c. Then

       2T-N+1 = 1+4b+3c+bc > 0.

   Hence q=5. The bound becomes 16(r-1)<=15r-1, giving r<=15.
5. The remaining prime choices are r=7,11,13. Respectively (N,T) are
   (105,48), (165,80), (195,96), and the remainders of N-1 modulo T are
   8,4,2. Each contradicts divisibility.

Lean formalizes all steps, including removal of the ordering hypothesis by
six order cases and the repeated-prime case. The only finite arithmetic at
the end concerns r<=15; it is checked by Lean tactics and the kernel.

## Provenance and comparison / 来源与比较

Selection considered Brocard's prime-square-gap problem and Lehmer's totient
problem. Brocard was not reserved. This agent fixed the three-prime Lehmer
subtheorem before implementing any proof or reading comparison proof files.
The mathematical route was recorded on the shared board before comparison.
`verification/first-independent-draft.lean` preserves the actual first draft;
failed and successful local Lean logs are retained separately.

The original declaration and import are archived in `source/` at
formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The live source brief retrieved on 2026-12-01 labels the parent as open,
find a proof, with no proved lemma in the imported source module.

The brief records @BigBastid's earlier formalization of coprimality,
squarefreeness and forbidden predecessor divisibility (2026-12-01 04:02 UTC).
Those are prior structural results, not claimed as this contribution.
Our proof of the complete three-prime exclusion was written independently;
the elementary common-prime argument is standard.

We inspected creelie/eLhmr at
`0cccef6b11f5a504da8a5500af06894d9e343aed`, credited to Deep Bhattacharjee.
Its Lean README explicitly says that exhaustive searches are not formalized.
Its `Three.lean` is about the last three primes after a prefix, particularly
divisor classes, congruences and search windows. It is not the direct
unconditional exclusion theorem stated here. `Basic.lean` proves more general
structural lemmas for both signs; `Thresholds.lean` proves quotient bounds;
`Barrier.lean` supplies a general mod-3 obstruction. We searched all Lean
sources for the explicit three-prime product / count-three exclusion and
reviewed the relevant theorem declarations. The standalone elementary
complete exclusion interface here is a concrete additional formalized case,
not a replacement for those stronger general tools or an asserted shortening
of their full development. Their code is not imported by this proof.

The comparison checkout uses Lean 4.34.1. It was read, not rebuilt; no claim is
made about verifying that development in this task. The MIT license and
relevant source snapshots are retained. Our own proof pins Lean 4.33.1.

GitHub PR searches for the exact source name and `lehmer_totient` returned no
items. This is a bounded comparison, not an exhaustive priority or novelty
claim. Some large current-main tree API reads failed; their failure is
recorded rather than interpreted as absence of a proof.

Historical mathematical reference: D. H. Lehmer, "On Euler's totient
function", Bulletin of the American Mathematical Society 38 (1932),
745–751, DOI 10.1090/S0002-9904-1932-05521-5. This work is an elementary
special case within that classical line of research.
