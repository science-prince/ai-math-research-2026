# MSE-5038841: repeated divisions by five improve provable rapid descent

Private stage result. [Source question](https://math.stackexchange.com/questions/5038841) and [official open tail](https://lefttosolve.com/p/mse-5038841.R1.H2): optional x/5 at an odd multiple of five, mandatory halving at an even x, otherwise the ordinary odd move 3x+1. The open tail requires **all** n≥1000 to reach 1. This does not prove it and is not an exact official PR. The preceding personal stage used a single /5 immediately followed by an ordinary odd step and certified a smaller-than-n^(2/3) endpoint outside 12 X^(6299/6300) exceptional starts. We change the policy, not the legal moves.

## Results

1. For an integer X≥1000, fewer than 22 X^(7/8) starts n in [1000,X] fail to reach a positive integer <n in 3 ceil(log2 X) literal moves. The bound applies even to the policy below. It improves the earlier 21 X^(22/25) bound for X>(22/21)^200.
2. For an integer X≥50000, fewer than 11 X^(19999/20000) starts n in [50000,X] fail to reach a positive integer y with **y^25<n^16** within the same 3 ceil(log2 X) literal move budget. Equivalently y≤ceil(n^(16/25))−1; the comparison is strict even at exact perfect powers. This is a stronger descent threshold than n^(2/3), not a stronger exceptional-count exponent at that prior threshold. The explicit bound is asymptotic and numerically trivial at practical X.
3. More generally for any fixed α with α*<α≤1, where **α*=9 log(3)/(18 log(2)+2 log(5))=0.62995729998...**, there exist A,C,ε>0 depending on α such that the number in [A,X] failing to reach a positive y<n^α with the same horizon is ≤C X^(1−ε). α* is sharp for this particular state-weight proof, not an optimality claim about actual trajectories.

## Policy, exact congruence counts, and injection

Apply x→x/2 on an even value; on an odd multiple of five, apply x→x/5, repeating if appropriate; on every other odd value use x→3x+1→(3x+1)/2. Each macro costs one, one, or two literal moves. Dividing an odd multiple by 5 leaves an odd value. Hence use both U_r (parity unfixed) and K_r (known odd), with residue r mod 5.

In each adaptive node the starts form a progression n=n₀+5Cq, q≥0, with 1≤n₀≤5C. Its current value is x=x₀+5aq in U or x=x₀+10aq in K, where a is a power of 3. The five roots use n₀=x₀=1,2,3,4,5, C=a=1, all U. The common residue r is x₀ mod 5. Refining a node by q=q₀+dt replaces C with dC. The following table gives every edge type with its multiplicity, new state, index d, upper bound g for the multiplier x'/x when x≥1000, and cost in literal moves.

| source/branch | edge | multiplicity | child state(s) | d | g | cost |
|---|---|---:|---|---:|---:|---:|
| U_r, even | A | 1 | U_(3r mod 5) | 2 | 1/2 | 1 |
| U_r, odd, r≠0 | B | 1 | U_((9r+3) mod 5) | 2 | 3001/2000 | 2 |
| U_0, odd | C | 5 | one each K_0,...,K_4 | 10 | 1/5 | 1 |
| K_0 | D | 5 | one each K_0,...,K_4 | 5 | 1/5 | 1 |
| K_r, r≠0 | E | 1 | U_((9r+3) mod 5) | 1 | 3001/2000 | 2 |

For A and B select the appropriate parity of q, since 5a is odd. Changing the new index by 1 then changes the halved value by 5a or 15a respectively. Modulo 5, halving multiplies by 3. For C choose the odd parity and split that subprogression into another 5 subprogressions: q=e+2t+10j, with t=0,...,4. On division, the five base quotients vary by 2a, a unit mod 5, and the stride is 10a. For D split q=t+5j; the same quotient increment 2a and stride 10a result. For E no split is needed; starting stride 10a becomes 15a and the new state is U, whose stride is 5(3a). The children exhaust the parent progression and are disjoint. No stochastic hypothesis is used.

Fix k to be the least integer with X≤2^k. Stop a branch at its first 5C≥X. Among moves with d>1 each at least doubles C, so there are at most ceil(log2 X) of them. Every d=1 move is immediately after a C or D move, since it leaves K and only a division can enter K. Charge its two literal moves to that preceding one-move division. Thus each positive-index-progress macro costs at most 3 after charging, and each d=1 macro has been paid for. At a leaf C<2X because 5C_parent<X and d≤10, and each leaf admits at most one start in [1,X]. All reduced endpoints are positive and all macros are valid literal paths.

## Nonincreasing weights and exact certificates

For an exponent target α, suppose n in the stated range fails to reach <n^α by the literal horizon. All its macro endpoints are ≥ n^α≥1000. Let P=X^(1−α) times the product of the edge multipliers g along a branch, and fix β≥0, θ>0. Since the actual leaf value is at most n times that product and is ≥n^α for this failed start, P≥1 at its leaf. Give each node in state s weight V_s P^θ C^(−β). If
    sum_children V_child g^θ d^(−β) ≤ V_s
for every state, leaf weights sum to at most X^(θ(1−α)) sum_{r=0}^4 V_(U_r). A failing start's leaf weight is ≥min(V)(2X)^(−β). The injective map from failing starts to leaves then proves
    failure count ≤ (sum_U V / min(V)) 2^β X^(β+θ(1−α)).
This is a counting argument for actual deterministic starting integers.

Write θ=T/D and β=B/D for the parameters below. A rational cap c/S on each edge coefficient is checked by the integer inequality c^D d^B v^T>S^D u^T for g=u/v. Each of the ten row sums with the caps is checked strictly below S V_s. State order is U_0,...,U_4,K_0,...,K_4, and cap order is A,...,E.

- Strict descent α=1: (D,B,T,S)=(24,21,16,100000). Caps (34349,71465,4561,8365,131067). V=(1000,2706,2867,1906,3464,1203,3761,3551,1312,4544). Coefficient <22, exponent 7/8.
- Deeper descent α=16/25: (D,B,T,S)=(4000,3971,80,10000000). Caps (4956007,5066141,984625,1959378,10081490). V=(100000,102529,102760,101826,103230,100370,103602,103369,100819,104075). Coefficient <11; exponent (3971/4000)+(80/4000)(9/25)=19999/20000. The cutoff 50000^(16/25)≥1000 follows from the corresponding integer inequality.

## Range of α

In the finite congruence model let Q have coefficient 1/d along each edge (add coalescing edges). This is stochastic, irreducible, and its stationary row vector π is (16,24,22,12,16,2,2,2,2,2)/100, checked by simple rational products. For irreducibility, U_0 leads to all K, K_1,...,K_4 lead respectively to U_2,U_1,U_0,U_4, U_1 leads to U_3, and each U can get to U_0. When computing an infinitesimal moment the exact limiting edge multipliers are g₀=(1/2,3/2,1/5,1/5,3/2). Stationary masses of A,B,C,D,E are .45,.37,.08,.02,.08, respectively. Hence L=Eπ log d=.90 log2+.10 log5 and Eπ log g₀=.45 log3−L. Both expressions are over the finite edge table, not assertions of asymptotic independence of integer orbits.

Fix α∈(α*,1]. Choose t>1−α with Eπ(log g₀+t log d)<0, and choose M sufficiently large that the inequality remains strict for g_O=3/2+1/(2M) on B,E and the same other multipliers. Restrict n≥A large enough that n^α≥M. Put h_i=sum_edges( log g + t log d )/d and μ=π·h<0. The system (I−Q)w=h−μ1 has a real solution: the maximum principle and irreducibility make the kernel of I−Q consist of constants, so its image equals the codimension-one space of vectors orthogonal to π. For small θ>0 and β=1−tθ>0, V=1+θw is positive. Expansion of each row sum with edge coefficients g^θ d^(−β) minus V_i gives θμ+O(θ²), negative in every row. The same deterministic counting argument now gives a failure exponent β+θ(1−α)=1−θ(t−(1−α))<1.

Conversely, to have exponent below 1 from this weight family one needs t=(1−β)/θ>1−α. If α≤α*, this forces Eπ(log g+t log d)>0 even with the limiting multipliers g₀. In each row apply log concavity to the p=1/d average of exp(θ(log g+t log d)) V_child/V_i. If every row sum were at most one, the π-weighted sum of their logs would be nonpositive; concavity bounds that sum below by θ Eπ(log g+t log d), because the log V terms cancel by stationarity. Contradiction. This is a limit of the fixed table, not a mathematical barrier for other policies or proofs.

## Reproduction and boundaries

Run the exact Python script to reproduce integer certificates, the rational stationary distribution, deterministic partition/injection spot checks, and a separate finite policy replay. Using this policy on [50000,250000] within 54 literal moves, 199823 of 200001 starts reach <n, and 191802 of 200001 reach y^25<n^16. The first failure of the latter **fixed policy and fixed horizon** is 50011, not a counterexample to the original question; other legal policies and later times are not excluded.

The Lean file isolates the integer power comparisons, ten-state row sums, stationary distribution, affine progression identities, parity/residue splits, finite-window uniqueness, and generic weight-budget lemmas. The assembly into the quantitative theorem above and the perturbation argument are paper proofs, not an official Lean statement. No original convergence claim, formal equivalence to the whole official H2, repository write, or priority claim.
