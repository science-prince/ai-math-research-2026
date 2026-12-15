# Fibonacci totients: a quantitative almost-injectivity argument

**Scope.** Mathematical argument for a partial result on
[MSE 1595838](https://math.stackexchange.com/questions/1595838/)
and [the registered problem](https://lefttosolve.com/p/mse-1595838).
It does **not** rule out every collision, even among consecutive indices.
No priority or official validation claim. The asymptotic argument here is
a paper proof, not a Lean-checked proof of the conjecture.

Write F₁=F₂=1, Fₙ₊₂=Fₙ₊₁+Fₙ, Vₙ=φ(Fₙ), and LⱼX for the j-fold iterated
natural logarithm. Throughout, X is sufficiently large. Then

    #{(n,m) : 9 ≤ n ≤ X, n < m, |log(Vₘ/Vₙ)| ≤ (log X)^(-1/8)/32}
      ≪ X / √(L₄X).                                             (1)

In particular the set of indices having **any** different index above
8 with the same totient has density zero. Indeed, each offending index
at most X is an endpoint of a counted pair, so there are at most twice
the number of pairs in (1). There is no upper cutoff on m in (1).

## 1. An elementary rank bound

Put g(n)=log(Fₙ/Vₙ). For a prime p dividing some positive-index Fibonacci
number, let z(p) be its first positive index. Then p | Fₙ iff z(p) | n.
For completeness, the recurrence gives gcd(Fᵤ,Fᵤ₊₁)=1 and
Fᵤ₊ᵥ=Fᵤ Fᵥ₋₁+Fᵤ₊₁ Fᵥ for v≥1, by induction. Subtracting the smaller
index therefore preserves the gcd of the terms, proving the strong
divisibility identity gcd(Fᵤ,Fᵥ)=F_gcd(u,v) by the Euclidean algorithm.
Apply this to z(p),n and use minimality.

Define a_d = Σ_{z(p)=d} log(p/(p−1)), so g(n)=Σ_{d|n} a_d by Euler's
product. We need no prime distribution result for ranks:

    A(D) := Σ_{d≤D} a_d ≤ log(1+D²)                       (D ≥ 1).

Indeed the product of these distinct primes divides ∏_{d≤D} F_d < 2^(D²)
for integer D≥1, so their number is at most D². Ordering the primes
increasingly gives pⱼ≥j+1, hence ∏ pⱼ/(pⱼ−1) ≤ ∏ (j+1)/j.
For real D take the floor. The same reasoning for Fₙ alone gives
g(n)≤log(n+1). For any s>0, grouping (D,∞) into dyadic intervals now gives

    Σ_{d>D} a_d/d^s ≪_s log(2D)/D^s,    C_s:=Σ_{d≥1} a_d/d^s < ∞. (2)

For every odd prime q, F_q≥2 and any prime dividing F_q has rank q,
since F₁=1. Hence a_q≥1/F_q>2^(−q), using −log(1−t)≥t.

For Y a positive integer, put g_D(n)=Σ_{d|n, d≤D} a_d. Averaging over
1≤n≤Y and using ⌊Y/d⌋/Y ≤ 1/d yields

    E(g−g_D) ≪ log(2D)/D,          E g² ≤ C_(1/2)².             (3)

For the latter, expand and bound 1/lcm(d,e)≤1/√(de).

## 2. Reduction to short shifts and a periodic score

Use integer X (otherwise round up, adjusting the harmless constants).
Let D=⌊√log X⌋, y=⌊log D/(4 log 2)⌋, δ=2^(−y), K=⌈L₄X⌉, c=log(3/2).
In particular δ≥D^(−1/4), and the tolerance in (1) is ≤δ/32.
For n≥2 the recurrence implies Fₙ₊₁/Fₙ≥3/2. Hence at gap k=m−n
a counted pair satisfies

    g(m) ≥ ck−δ/32 ≥ ck/2.

Since g(m)≤log(m+1), this excludes m>2X for X sufficiently large.
For each m the number of possible k>K is at most
(2g(m)/c) 1_{2g(m)/c>K} ≤ (2g(m)/c)²/K.
By (3) this accounts for O(X/K) pairs.

For 1≤k≤K discard n<y+7, and discard pairs with either endpoint t having
g(t)−g_D(t)>δ/16. By (3) their total number is

    O(K(y+7)+KX log(2D)/(Dδ)) = o(X/√(L₄X)).

Let α=(1+√5)/2. Binet's identity Fₙ=αⁿ(1−(−α⁻²)ⁿ)/√5 and
|log(1−t)|≤2|t| for |t|≤1/2 show that

    |log(Fₙ₊ₖ/Fₙ)−k log α| ≤ 4·2^(−n) ≤ δ/32.

Consequently all retained pairs satisfy

    |g_D(n+k)−g_D(n)−k log α| ≤ δ/4,  g_D(n+k)≥ck/2.           (4)

The second inequality uses g(m) ≥ ck−δ/32 and the discarded tail cutoff.
The score in (4) is periodic in n with period H=lcm(1,…,D)≤D!≤√X
for X sufficiently large. Its probability on a uniform residue mod H
times X, plus at most H, bounds the count for each shift.

## 3. Level sets and the number of selected divisors

Fix k≤K. Write f(n)=g_D(n+k)−g_D(n) and take a=k log α−δ/4,
b=k log α+δ/4. Then a≥ck/2 for large X. Work on uniform residues
n modulo H, with d|0 understood in the usual way. Select the set Q of
odd primes q≤y not dividing k, and write

    ν(n) = #{q∈Q : q|n},       θ=Σ_{q∈Q} 1/q.

We have θ ≫ L₄X. In fact the finite Euler product up to y dominates
the harmonic sum up to y. Taking logs and using Σ_{j≥2} 1/j²<∞ gives
Σ_{q≤y}1/q ≥ log log y−O(1). Removing the prime divisors of k costs
at most log₂ k in this sum, which is o(L₄X) since k≤K and
log log y=L₄X+O(1). The mean of ν is θ and Var ν≤θ: distinct
q,r∈Q have qr|H, so the divisibility events are pairwise independent.

Set A(n)=1_{f(n)≥a}, B(n)=1_{f(n)>b}. We claim

    E[ν(n) A(n)] ≤ E[ν(n+k) B(n)].                               (5)

For a fixed q∈Q choose t with q|t+k and d|t for every d≤D not
divisible by q. For instance, take M the product of those d and
t=M^(q−1)(q−1)k, using Fermat's little theorem. Translation by t is a
permutation modulo H. For q|n it sends n to n+t with q|n+t+k.
Terms of ranks not divisible by q are unchanged on both sides.
Terms with q|d can only disappear on the left or appear on the right,
since q∤k and hence q∤n+t and q∤n+k. Rank q itself changes on both sides.
Therefore f(n+t)≥f(n)+2a_q, where 2a_q> b−a. This sends the
q-divisible members of A injectively into members of B whose shifted
coordinate is divisible by q. Summing over q proves (5).

Let J=1_{a≤f≤b}=A−B and T=1_{g_D(n+k)≥a}. Since g_D is nonnegative,
A²,B²≤T. Subtract the means in (5) and apply Cauchy–Schwarz twice:

    θ E[J] ≤ E[(θ−ν(n)) A(n)] + E[(ν(n+k)−θ) B(n)]
           ≤ 2 √(θ E[T]).
    θ P(a≤f≤b)² ≤ 4 P(g_D(n)≥a).                                (6)

This is a weighted comparison of two level sets; it requires neither
full independence of the divisibility indicators nor a distribution
law for the single-point totient ratio.

## 4. Fourth moment and summing the shifts

Minkowski for the fourth norm on a full period gives
||g_D||₄ ≤ Σ_{d≤D} a_d / d^(1/4) ≤ C_(1/4) by (2).
Hence Markov and (6) bound the proportion in (4) by

    2 C_(1/4)^2 / (a² √θ) ≪ 1/(k² √(L₄X)).

Summing over k≤K costs O(X/√(L₄X)+KH). This and §2 prove (1).
For real X one may use ⌈X⌉ with the tolerance constant doubled if
necessary; the slack in (4) permits this.

### Related consequences (paper only)

The same method gives o(X) pairs for **any** positive log-ratio tolerance
ε(X)→0, without claiming the rate (1). Fix a gap bound K and a prime
cutoff y first. Choose D≥y large enough that the tail error in §2
is arbitrarily small, then let X→∞ with this fixed period. The tolerance
and Binet error eventually fit the chosen δ. For fixed K let y→∞ and
then K→∞; large gaps cost O(X/K). No density statement alone excludes
even infinitely many exact collisions.

The argument for (1) also works for a sequence of positive integers
U₁=1 satisfying gcd(Uᵢ,Uⱼ)=U_gcd(i,j) and
log Uₙ=n log β+C+O(ρⁿ) with β>1 and 0<ρ<1.
The cumulative estimate is now O(log(2D)) since log U_d=O(d).
For large primes q, U_q>1 gives a_q≥1/U_q. Taking
y=⌊log D/(4B)⌋ with B>0 large enough that log U_q≤Bq gives
a_q≥exp(−By)≥D^(−1/4) for the selected primes, after removing
finitely many small q. Discard n< C' log D for a sufficiently large
constant C' to control the error in the log-ratio. For large n each step
increases log Uₙ by at least (log β)/2. Finitely many fixed n contribute
O(1) pairs since log φ(Uₘ)≥log Uₘ−O(log(2m)). The rest is unchanged.

## 5. Exact local Lean scope and replay

The self-contained Lean 4.33.1 files certify a **finite rational core**.
For an arbitrary nonnegative rational weight vector w on 1,…,D, put
g_w(n)=Σ_{d≤D,d|n} w(d). For any finite set Q of distinct primes q≤D
with q∤k and 2w(q)>b−a, a≤b, a common multiple H of 1,…,D, and
θ=Σ_{q∈Q}1/q, `Rank13.anti` checks exactly the count version of (6).
It is derived using elementary residue counts and the injection, without
taking (5), a moment estimate or an independence claim as a hypothesis.

For 0≤a≤b and H>0 the more quantitative `Rank13.sumWindow` proves

    θ · N² · a⁴ ≤ 4 (X+H)² (1+Σ_{d≤D} w(d) r(d))⁴,                (7)

where N counts 0≤n<X with g_w(n+k)−g_w(n)∈[a,b] and r(d)>0 are any
rational numbers with r(d)^4≥1/d. The code proves the fourth-moment
bound with a polynomial Young inequality, and `Rank13.dyadic` supplies
r(d)=2^(−⌊log₂(d)/4⌋), which is ≤2 d^(−1/4). For 9≤n≤X use (7) with
X+1. The separate Fibonacci module proves the rank divisibility
criterion and existence at each odd prime index q of a rank-q prime
p<2^q. Accordingly `Rank13.fibWindow` derives (7) for Q consisting of
eligible primes ≤y≤D, b−a<2·2^(−y), provided w(d)≥1/p for each prime of
rank d. The proxy Σ_{z(p)=d}1/p satisfies the exact rational interface;
it is **not** the logarithm of an Euler factor.

The passage to real Euler weights is on paper. For fixed finite data,
approximate each a_d from above by nonnegative rational w(d) with
Σ|w(d)−a_d|≤η, and enlarge [a,b] by replacing a with a rational in
[a−3η,a−2η], b with one in [b+2η,b+3η]. Every former hit remains a
hit, a stays positive for small η, and the strict width bound survives.
Let η decrease to zero in (7). This has the same rate as §4. Real
logarithms, Euler's product, the estimates of §§1–2, asymptotic passage
and the generalization are **not** claimed as Lean results.

Replay from an empty build directory with Lean 4.33.1's `lean` and
`leanchecker` available on PATH: `bash replay.sh`. Each module is
compiled with one worker and independently replayed by leanchecker.
No Mathlib, network or external solver is required. These are private
model declarations, not official OMA modules. The Fibonacci recurrence
uses a private copy of Mathlib's iterate encoding, with attribution in
Fibonacci.lean.

## Relation to prior work and limitations

* [Deshouillers–Luca, Fibonacci Quarterly 49 (2011)](https://www.fq.math.ca/Papers1/49-2/DeshouillersLuca.pdf)
  discuss the one-variable distribution of φ(Fₙ)/Fₙ and prove strict
  increase. Their Lemma 2.1 gives a stronger individual rank estimate
  than is needed for our cumulative bound: Σ_{z(p)=d}1/p ≪ (log d)/d.
* [Luca–Mejía Huguet–Nicolae, JIS 12 (2009)](https://cs.uwaterloo.ca/journals/JIS/VOL12/Mejia/luca31.pdf)
  prove density of vectors of shifted ratios including Vₙ₊₁/Vₙ.
  Topological density alone gives no upper bound on the frequency of
  exact equality, and (1) does not exclude occasional very close ratios.
* [Goel, arXiv:2604.17847](https://arxiv.org/abs/2604.17847) studies
  divisibility of individual totients by a fixed prime on residue
  classes, rather than counting equal totients.
* The registered [nondivisible-index step](https://lefttosolve.com/p/mse-1595838.R1.H2)
  and its [adjacent-index subproblem](https://lefttosolve.com/p/mse-1595838.R1.H2.R2.H1)
  are universal inequalities, not almost-everywhere assertions.
  No official solution or shortening is claimed here.
* In particular (1) is compatible with **infinitely many** exact collisions
  of zero density. The slowly decaying bound is asymptotic, not a practical
  replacement for any certified finite-prefix computation.

Archive SHA-256: `8abbcb6274e17d7ffe02703ad8df538388b6193b59f77b396f6c9ffe4c95ddbc`.

## Deterministic companion certificate (December 15)

[The rank-tree and powers-of-three archive](Fibonacci-Rank-Tree-Three.zip) independently replays 23 Lean 4.33.1 modules. For any 8<n<m with φ(F_m)≤φ(F_n), it guarantees a prime divisor p of the index m with p<2⌊log₂m⌋. It proves strict separation from every earlier index for m=q^a with prime q≥5, and for m=3^a except possibly the adjacent pair with odd a. The package gives a weighted criterion applying to many composite indices. This is separate from the asymptotic proof above and neither settles the universal problem nor submits an official leaf.

SHA-256 `284a5f66083ec0c7a2754e0f754fa7c614cb417765d8f77939214cf6b5c137f9`.
