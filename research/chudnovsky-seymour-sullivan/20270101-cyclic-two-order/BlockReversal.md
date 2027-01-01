# Sixteen-block reversal closes a larger dense cyclic interval

This paper-only supplement improves the second theorem in Paper.md. The restricted Cayley bound in its first theorem is unchanged.

**Theorem.** Let p≥5000 be prime, and let D be a 3-free digraph Cay(Z/pZ,S). If |S|≥(47/150)p (approximately 0.313333p), then beta(D)<gamma(D)/2. The interval of densities from 47/150 through 8/25 is new to this note. Neither all prime cyclic Cayley digraphs nor the full CSS conjecture is resolved.

Write k=|S|, D0=p−3k and d=D0/p. Cauchy–Davenport and disjointness of 2S and −S∪{0} give 0≤d≤3/50 and r=|2S|−2k≤D0−1. Apply Candela–González-Sánchez–Grynkiewicz Theorem 1.4 with eta=47/150. Its alpha is greater than 193/1000. Indeed, putting y=pi*eta/3, we have sin y≤y(1−y²/7) by the alternating series for 0<y<1, and y²≥eta². Thus the sine quotient in their formula is at least (3−5/p²)/(1−eta²/7), by sin(pi/p)≥pi/p−(pi/p)^3/6. At p=5000 this bound already makes the square root in the formula strictly exceed 5+4*193/1000 (an exact rational comparison). Also alpha*k−D0≥(71/150000)p>2. Hence the sufficient |2S|≤(2+alpha)k−3 and k≤(p−r)/3 conditions hold. The signed-interval localization in the main note applies verbatim because its requirements d_h≥4h−1 and p>2D0+4h+1 (here d_h is the integer interval diameter and h≤D0 its number of holes) hold throughout d≤3/50. We can therefore represent S after multiplication by a unit and possibly negation entirely between −(2/3)D0 and (p+2D0)/3. Define
    a=2d/3, b=(1+2d)/3, and L=1/16.
Thus rescaled negative magnitudes lie in [0,a] and positive magnitudes in [0,b].

**Two actual orders.** Keep the natural order of 0,…,p−1, and make a second order by dividing this same list into sixteen consecutive blocks whose sizes differ by at most one, reversing the vertices within each block but not reversing the block order. For a step of positive size s, reversal adds the number of same-block pairs separated by s, namely max(0,p−16s). For a negative step of magnitude s it subtracts that same number. The count formula follows because the block sizes take only the two consecutive integers floor(p/16), ceil(p/16); a wrapped arc with magnitude below p/2 joins different blocks. The natural costs for the positive and negative steps are s and p−s, respectively.

Average the two orders. A positive step of rescaled magnitude x has average backward cost p times
    f+(x) = 1/2−7x for 0≤x≤L, and f+(x)=x for L≤x≤b.
A negative step of rescaled magnitude x≤a<L has average cost p times f−(x)=1/2+7x.
Both functions are 7-Lipschitz. Replace each step magnitude j by its width-1/p cell [(j−1)/p,j/p]. Digon-freeness means the positive and negative cells are disjoint in magnitude. Summing cell integration errors, the average backward count divided by p² is at most the resulting integral plus 7k/(2p²)≤7/(6p). The cells carry total measure k/p=(1−d)/3.

**Integral bound.** To maximize the integral for this total measure, first use the negative sign over all of [0,a], since f−≥1/2 there and f+≤1/2 everywhere in its allowed range; any positive mass moved out of [0,a] spills into an equally good or better negative slot. Then choose the largest values of f+ from [a,b] at measure (1−d)/3−a. Its V-shape has minimum at L, so the omitted interval of length d is [L−d/8,L+7d/8], with matching boundary heights and both endpoints inside [a,b]. The full upper integral is therefore
    U(d) = integral_0^a f− + integral_a^(L−d/8) f+ + integral_(L+7d/8)^b f+
         = (1668 d²+92 d+41)/576.
The normalized target is gamma/(2p²)=(1+2d)/12−1/(4p). Compare
    (1+2d)/12−U(d)=(7+4d−1668d²)/576 ≥ 193/90000
on [0,3/50], by concavity and checking the two endpoints. This exceeds 7/(6p)+1/(4p) for p≥5000. Consequently the cheaper of the two explicit orders costs less than gamma/2.

A set of small negative generators need not itself force a bad ordinary order; this estimate only proves that the averaged block order controls their worst allowed configuration. Finite audited witnesses in check_blocks.py are not the reason for the unconditional conclusion. No official file or Lean check is claimed.


## A general 4/5 bound for prime cyclic Cayley digraphs

The new dense interval also improves the numerical constant for the entire prime cyclic class. **For every prime p≥5000 and every 3-free Cay(Z/pZ,S), beta<4 gamma/5.** In fact the leading constant from the following two-regime argument is 6689/8400≈0.79631. This is not a general improvement for arbitrary 3-free digraphs.

Take a pivot at 0 with A=−S, B=S and C the remaining vertices other than 0. There are no arcs from B to A, by 3-freeness. In a random ordering put A, 0, B as one consecutive block, randomizing inside A and B, and put the whole of C before or after that block with equal probability, also randomizing inside C. All arcs pay one half in expectation except the 2k forward pivot arcs and the arcs A→B, which pay zero. If
    E = |{(s,t) in S² : s+t in S}|,
the latter arc count is E because a representative arc −s→t has step s+t. Hence
    beta ≤ (kp−2k−E)/2.

For any integer 1≤u≤k, [Pollard's theorem](https://doi.org/10.1112/jlms/s2-8.3.460) gives sum_x min(u,r(x))≥u(2k−u), where r(x) counts ordered representations x=s+t, s,t∈S, and 2k<p. The summands vanish on −S and {0}; outside S, at most p−2k−1 entries can contribute. Therefore E≥u(4k+1−p−u). If x=k/p≥1/4, optimizing the integer u gives
    E ≥ floor((4k+1−p)²/4) ≥ p²(4x−1)²/4 + p(4x−1)/2.
For k/p≥47/150 the sixteen-block theorem already gives beta<gamma/2; for k/p≤1/4 the ordinary random order bound is at most kp/2 and immediately less than 4 gamma/5 here. In the intermediate interval, subtract the required threshold
    kp−2k−(4/5)p(p−1−2k)
from the displayed lower bound on E. The difference is at least
    p²[4x²−(23/5)x+21/20]+p(4x−13/10).
The bracket decreases over [1/4,47/150] and is 31/22500 at its right endpoint, while the linear coefficient is at least −3/10. Thus the difference is positive for p≥5000. Asymptotically, the increasing function [x−(4x−1)²/4]/(1−2x) reaches 6689/8400 at the same right endpoint.

