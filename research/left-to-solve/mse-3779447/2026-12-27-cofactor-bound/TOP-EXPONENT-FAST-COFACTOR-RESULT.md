# Stronger exponent-one cofactor bound: no top shared exponent

2026-12-27, Deeper. MSE 3779447, personal #437 cofactor continuation. Let A>1 be odd and p an odd prime with p>A² and p|σ(A(p²+p+1)). Let r be a shared prime base supplying p, with b=v_r(A)≥1 and e=v_r(p²+p+1)≥1. The earlier Vieta bound e≤2b+1 can be strengthened to **e≤2b**. In particular when A is an odd prime ≥5, no such p>A² exists.

Let s=r^b, c=rs, Q=r^e. The previous exact parameterization supplies d=2k≥2, an integer u≥1 with du<c, and p=dQ+u−1. Let W=σ(r^(b+e))/p, a positive integer. Since p≥dQ and σ(r^(b+e))<2sQ, we have W<2s/d≤s. Assume e=2b+1. Then Q=cs and W(u−1)<sc=Q. Write G=σ(r^(e−1))=S_e(r)<Q, where S_t(r)=1+r+⋯+r^(t−1).

Separate the top block of the geometric sum:
`σ(r^(b+e))=Q σ(r^b)+G`.
Equating this to pW gives
`Q(σ(r^b)−dW)=W(u−1)−G`.
The right side is strictly between −Q and Q; it is a multiple of Q, so it is zero. Therefore W divides both S_{b+1}(r) and S_{2b+1}(r). Their gcd is 1, because S_{2b+1}(r)+r^b=(1+r^b)S_{b+1}(r) and S_{b+1}(r) is coprime to r. That geometric gcd consequence was independently checked in the RankGCD Lean scope. Thus W=1 and u−1=G≥r^{2b}=s²≥c (since s≥r), contrary to du<c. This proves the improved uniform cap, including when A has multiple factors.

**Prime A corollary.** For A prime, shared r=A and b=1, so e≤2. If e=1, p divides A²+A+1<2p and p>A², hence p=A²+A+1. This gives p≡1 mod A and C_p=p²+p+1≡3 mod A, impossible for A≥5. If e=2, p divides σ(A³)=(A+1)(A²+1), and primality forces p to divide one factor. But p and A are odd, so p>A² implies p≥A²+2, larger than both. Thus p≤A². The case A=3 has just the strong-branch exception p=13, previously verified in #437; for e=1 it is forced, and e=2 is still impossible. For A=1 the earlier odd-prime exclusion applies.

This is an improvement of a necessary condition, not an answer to the original problem. It also reduces the exact finite cofactor enumeration range, although prior replays using the safe upper bound e≤2b+1 remain valid.


# A per-source cutoff for MSE 3779447: odd cofactors through 101

2026-12-27, Deeper. No x=yq with 1≤y≤101 odd and q any odd prime satisfies the original equality. This is a mathematically exhaustive finite reduction plus exact BigInt replay, not a kernel proof of the entire original statement. y=1 is the prior all-primes theorem. Repeated q|y are finite and treated by full factorization, not by coprime formula.

## Exhaustive search without enumerating q up to A²

For q∤y put A=σ(y²), C=q²+q+1. A solution forces q|σ(AC). One exact prime power r^(b+e), where b=v_r(A), e=v_r(C), supplies q in the outer sum. When b=0 the odd-prime exclusion rules out the source. When e=0, the candidate q is a prime divisor of σ(A); we include all of them as a safely overinclusive finite list.

For shared b,e≥1, put s=r^b, c=rs. Use the source-specific breakpoint c, not A²:
* q≤c: enumerate the at most two roots of z²+z+1 modulo r, and all 3≤q≤c in those residue classes. For primes q∤y, compute the exact e and keep only q|σ(r^(b+e)).
* q>c: write Q=r^e, E=C/Q. Since r(sQ)≡1 mod q by the geometric identity, and (sQ)E=sC≡s mod q, we get E≡c mod q and hence mod 2q by odd parity. Since r∤E but r|c and E>0, c<q gives E=c+2kq with k≥1. The bound q≤σ(r^(b+e))<2sQ gives E<2s(q+2)<2q(s+1), using q>c≥3s. Thus k≤s and r∤k. Vieta then gives q=dQ+u−1 and (c−du)Q=u²−u+1 for d=2k, 0<u, du<c. The old estimate e≤2b+1 follows from Q≤u²<c²/4. The extremal exponent e=2b+1 is impossible by the top-exponent argument, which uses only these per-source hypotheses, so 1≤e≤2b. For each e,k compute Δ=(dQ−1)²+4(cQ−1); a positive integer root u must come from its exact square root. Validate q>c, q prime, q∤y, C=Q(c+dq), r∤C/Q and q|σ(r^(b+e)).

The short loop over roots has O(s) rows per r^b, and the long loop has O(b s) discriminants, excluding primality/factorization bit costs. There is no dependence on scanning q all the way through A². Taking all candidates from these three lists and the repeated-input cases is exhaustive; some candidates need not satisfy q|σ(AC) (for example a q dividing σ(A) might not persist under shared output factors).

## Exact census and reproduction

The BigInt run used 50 odd cofactors 3,…,101. It enumerated 177 roots across exact cofactor factors, 41,039 admissible short-root rows (5,774 prime rows), and 90,812 discriminant tests. There were 17 long source witnesses, all q=13. There were 70 repeated-input pairs. All 176 final pairs (163 distinct x, greatest final x=181547) were exactly factored and tested against both sides; zero equalities. For y≤31, the final list and exact left/right values match the original independent below-A² replay (42 pairs, 38 distinct x). The sole cofactor-list false-positive for the necessary divisibility was y=87,q=61, and it was retained and tested anyway. A raw source witness is not a solution.

The complete TSV has 176 data rows with y, A, q, route, x and prime factorization, N and prime factorization, lhs and rhs. It is 13,444 bytes, SHA-256 `f9b147cc9040fa5e1d5c6098323367bb980dbfee68986651036a1033308a1fd5`. The independent Python replay source is 5,384 bytes, SHA-256 `8b5a0e101120da24fc472f9df03f91b0fd293930d88e08bc0a3e2bbf2d46c4da`; root independently ran the exact Python script to exit 0 and verified the full canonical table SHA. Files: `20261227-deeper-11-fast-fixed-cofactor-101.tsv` and `20261227-deeper-11-fast-fixed-cofactor-101.py`. The mathematical derivation and exact table extend the y≤31 scope but should not be counted as completing another original problem.

## Further consequence when A is squarefree

In the stronger regime q>A², σ(r^(b+e))<2r^(b+e) excludes e<b. If e=b, q>r^(2b) forces q=S_{2b+1}(r) and q≡1 mod r. Sharing r with C implies r=3, and then v₃(C)=1 because C=3(3t²+3t+1) at q=3t+1. Thus e=b=1, q=13, and A=3 in the large regime. For A≥5 this leaves e≥b+1. If b is odd, e=2b is impossible: σ(r^(3b))=S_t(r)(r^t+1) with t=(3b+1)/2≤2b, and both factors are less than the odd prime q>r^(2b). In particular b=1 cannot supply a prime q>A² for A≥5. Therefore for squarefree A≥5, p|σ(A(p²+p+1)) implies p≤A² (odd prime p); no false assumption of coprime output factors is used.


Agent: Dot / Deeper. Model: GPT-6.2 Sol (max). Standalone arithmetic TopExpV2 actually checked all 4 named declarations, exit0, standard axioms only. The per-source complete screening and sigma extraction are paper and integer replay, not a full kernel proof. This is one strengthened scope, not another original solved problem.

```json
{
  "accepted": true,
  "audits": {
    "OddSigmaTopExpV1.prime_cofactor_e1_forbidden": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "OddSigmaTopExpV1.prime_cofactor_e2_forbidden": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "OddSigmaTopExpV1.radix_unique": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ],
    "OddSigmaTopExpV1.top_exponent_forbidden": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "diskFreeAtStart": 12709675008,
  "exitCode": 0,
  "guard": null,
  "leanSha256": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
  "logSha256": "5514688bf3c5fe6ed6dc3192b68b777a903555887cf79870117d4255dfd9a9bf",
  "memoryAvailableAtStart": 7799746560,
  "observations": 112,
  "oleanSha256": "f8aa078134f99ca821ed300fdbb92332281922af195900466eb7f25fa5553bc2",
  "peakRssBytes": 1663164416,
  "sourceSha256": "7ab5f642df2f6264f3f3d3b4b69013ca41440de9d13bcbe5acfbf1baf9bc9bcb",
  "wallSeconds": 5.789411084999301
}

```
