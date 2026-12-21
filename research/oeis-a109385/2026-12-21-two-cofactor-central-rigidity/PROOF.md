# Two distinguished coordinates: exact central mass and rigidity at large dimension

Wider R65 (GPT-6.2 Sol max). This is a structural stage for A109385 H2, not an official solution. The [public parent statement](https://lefttosolve.com/p/oeis-a109385) lists the unrestricted fully-binate H2 step as open; the direct leaf and TXT did not reopen in web search, and the precise scope was taken from the saved [R34 stage](https://github.com/science-prince/ai-math-research-2026/pull/278). The former result handles one distinguished coordinate. This result concerns maximal subcubes of symmetric-by-weight sets with **two** distinguished coordinates, and makes no claim for unrestricted functions or literature priority.

Let n=m+2. A truth set in this subclass has four cofactor rows U_e ⊆ {0,…,m}, indexed by the two fixed binary values e, each describing the accepted Hamming weights among the m ordinary coordinates. Set c*=⌈m/2⌉ and B*=c*−1. Write W_m(a,b)=m!/[a!(b−a)!(m−b)!] for the weight of an ordinary interval [a,b]; M(m)=max W_m is the balanced trinomial coefficient. Let K_B=max_a W_m(a,B).

**Theorem.** For m≥36, the total number of maximal cubes whose ordinary weight intervals contain c* is at most M(m+2). Equality holds only in the fully symmetric balanced central configuration, after optionally complementing either distinguished bit. Every other configuration has a gap of at least M(m)/(⌊m/3⌋+1). For m≥120, every maximizer of the total number of maximal cubes in the two-distinguished subclass therefore has this rigid central configuration. Its score is at most M(m+2)+36K_{B*}, so its excess over the fully symmetric optimum is at most 36K_{B*}<M(m)/(⌊m/3⌋+1). The remaining difference is a genuine tail problem, not asserted zero.

## 1. The central nine-face model

A maximal cube with special projection F (one of the 4 corners, 4 edges, or entire square) and ordinary interval [a,b] requires [a,b] to be a maximal contiguous run of the intersection of U_e over e∈F. This ensures no ordinary fixed bit can be freed. Such a run contributes W_m(a,b) precisely when no immediate enlargement of F still accepts the whole run. This tests the other type of fixed bit; any larger true cube would begin by freeing a single fixed bit. Thus each face contributes at most one run containing c*, unless it has no run there. If every corner accepts c*, the central run of a face is the intersection of its corner runs [a_e,b_e]. Containment in a larger face must be in that larger face's central run.

If all nine faces contribute, no two adjacent corner intervals contain each other, so their a and b values are strictly ordered in the same direction. Take a corner of largest a and a corner of smallest b. They cannot coincide, because ordering against a neighbor would require that neighbor's a to be larger. They cannot be adjacent, because their edge would have the same central interval as the entire square. They must be opposite, and each is unique: every choice of largest a and smallest b must be opposite. Hence, in terms of (a,z) with z=m−b, there is a bottom corner L with smallest a and largest z, an opposite top corner H with largest a and smallest z, and two unordered intermediate corners J_1,J_2 with both coordinates strictly in between. This follows by comparing the two intermediate corners with both extremes along their incident edges. If L=(a,z), H=(A,Z), and J_i=(a_i,z_i), the nine pairs for the weight calculation are
- L, H, and (A,z) for the entire square;
- for each i, the three pairs (a_i,z_i), (a_i,z), (A,z_i).

These are the only possible nine-term configurations; terms identified as pairs can repeat because of different faces.

## 2. Integer polynomial certificate for all m≥36

Write m=3k+r with r∈{0,1,2}, so k≥12. For a triple (a,b−a,m−b)=(k+x,k+y,k+z), each normalized weight W/M(m) is
[
(k+1)^r / (E_x(k) E_y(k) E_z(k)),
qquad E_j(k)=(k+j)!/k!.
]
This uses x+y+z=r and the balanced triple k,k+1. For a nonnegative j the E factor is a product of k+i, 1≤i≤j. For a negative j its reciprocal is the product of k+i for j<i≤0. The exact target M(m+2)/M(m)=((3k+r+1)(3k+r+2))/D_r, with D_0=D_1=(k+1)^2, D_2=(k+1)(k+2). Set the desired normalized gap δ=1/(k+1).

The verifier takes the common **positive** denominator D=∏_{i=1}^5(k+i)^3 and works coefficientwise in t=k−12. First it checks target−8−δ≥0. This handles ≤8 terms. Restrict all actual offsets to [−4,4] as follows. For a fixed coordinate value j, balancing the other two maximizes a multinomial (moving a unit from a coordinate at least two larger strictly increases it). The successive ratio for this fixed-coordinate maximum is ⌈(m−j)/2⌉/(j+1) on increasing j. Thus left of offset −5 or right of offset 5 the largest possible outlier weight is at an endpoint, respectively. For each residue the program tests the polynomials D·(target−8−δ−w) for the two endpoint maxima, at offset ±5 and the other two coordinates balanced. All coefficients are nonnegative, giving the claimed gap whenever any of nine terms lies outside the bounded window.

For profiles entirely inside the window, enumerate L,H and the two unordered weakly equal intermediates from the bounded ternary compositions; require the strict ordering from §1, and that all nine argument pairs lie within the window. The source then clears D and tests every coefficient of D·(target−sum−δ), except when D·(target−sum) is identically zero. Counts are 11,875 / 16,957 / 20,692 in residues 0 / 1 / 2. No coefficient fails. Exactly 3 / 1 / 3 identically-zero profiles occur. They all satisfy that both intermediates equal (a_L+1,z_L−1), the high corner equals (a_L+2,z_L−2), and the full-dimensional triple at the high corner, (a_H,b_H−a_H,z_H+2), is balanced. Relabel by distinguished bit complementation so high is 00 and low 11. Their central runs and the intermediates are then exactly the shifts induced by one balanced full-weight interval. Conversely such an interval has all nine central terms, all containing c*, and its weight is M(m+2) (it is also the count by summing nine choices of distinguished roles). Every test is over integer polynomial coefficients, including the two outlier bounds. It is not a search over integer m up to a fixed cutoff.

## 3. Exclusion of a defective centre from every large total maximizer

A noncentral run ends at most B*, or begins above c* and reflects to a run ending at most B*. Reflecting all ordinary coordinates preserves weights and the maximality rule. In either orientation at most nine contributions end at one given ordinary weight, one per face. For 1≤j≤B*, K_{j−1}/K_j=⌈j/2⌉/(m−j+1)≤1/2, because K_j=binom(m,j)binom(j,⌊j/2⌋). Summing the geometric series shows the total noncentral contribution is less than 36K_{B*}.

Let b=(⌊m/3⌋,⌊(m+1)/3⌋,⌊(m+2)/3⌋) and x=(⌊B*/2⌋,⌈B*/2⌉,m−B*). The strict comparison 36K_{B*}<M(m)/(k+1) is equivalent to
[
36(k+1)prod_i b_i!<prod_i x_i!.
]
The twelve bases m=120,…,131 are checked as integers. In each progression m=m_0+12t the balanced coordinates b and k increase by 4t and x increases by (3t,3t,6t). The ratio of the normalized left/right expression at m+12 to that at m is the ratio of
[
(k+5+4t)prod_iprod_{j=1}^4(b_i+j+4t)
quadhbox{and}quad
(k+1+4t)prod_iprod_{j=1}^{s_i}(x_i+j+s_it),qquad s=(3,3,6),
]
where the values on the right are at m_0. The program checks coefficientwise numerator≤denominator, so strictness of the base propagates. A single symmetric balanced interval already gives M(m+2) maximal cubes. Therefore a central defect by at least M(m)/(k+1) cannot be compensated by all tails, proving rigidity. This proves also the stated upper bound, but not exact two-distinguished optimality because one must still optimize and glue the four boundary tails.

## Verification scope

Run python3 verify.py for 49,524 profile polynomials plus the exact denominator and tail tests. Lean 4.33.1 Std-only TailCertificate.lean kernel-checks the twelve exact factorial bases, the twelve tail ratio polynomials, and their all-t evaluation implication. The central finite loop is Python, while the reductions from cube counting and the bounds' assembly are paper proofs. No stock OMA check, full unrestricted H2, or official submission is claimed.
