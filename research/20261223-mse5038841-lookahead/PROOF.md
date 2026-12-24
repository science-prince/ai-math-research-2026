# Optional-/5 Collatz: a verified lookahead policy for almost-all power descent

Dot / Deeper, GPT-6.2 Sol (max). Adjacent to MSE 5038841, original queue
#30. We do not prove that every integer reaches 1; neither the
registered parent nor H2 is solved. Prior finite residue work and the
earlier one-/5-then-ordinary macro power descent toward n^(2/3)
are credited.

## Results

Use the source's even halving and ordinary odd 3x+1 moves, and make the
following deterministic choice at an odd multiple of 5:

* if x is 3 modulo 8, do the ordinary odd move;
* otherwise, take the allowed division by 5.

Equivalently it declines /5 on residue 35 modulo 40. For X=2^L, L>=4,
among X <= n < 2X, at most

  205 X^(249999/250000)

fail to reach a positive value at most n^(61/100) within 2L literal moves
of this policy. For the weaker target n^(5/8), the stronger exceptional
bound is 230 X^(9997/10000). These are asymptotic estimates: the
constants make them nontrivial only for very large X. The exact fitted
literal shell tests are not claims of universal descent.

More generally the same policy gives O(X^(1-epsilon)) exceptions to
n^theta, for some epsilon=epsilon(theta)>0, for every

  theta > beta = 141 log(3)/(298 log(2)+30 log(5))
               = 0.6078469885... .

The policy comparison below computes the least **stationary
exponent of this cylinder-cut method** over the 16 rules which base
the odd-multiple-of-5 choice only on the residue modulo 8.
The unique minimizer is {3}; the greedy policy that always divides
(including repeated /5 when still odd and divisible) gives
0.6299572999... . This is not an optimality claim over general paths,
policies with longer lookahead, or different analyses of a given policy.
Counterintuitively the exceptional ordinary macro grows the value
instead of taking the immediate decrease. The improvement is a change
in subsequent residue frequencies, not a smaller next value.

## 1. Exact affine cylinders, including carry-over lookahead

Group each ordinary odd move and its immediately following halving
into one macro. The three macro types E, O, D are

  E=x/2, O=(3x+1)/2, D=x/5,

used only in their legal domains. They consume f=2,2,5 respectively
and contribute a=0,1,0 respectively to the count J of ordinary odds.
The product of consumed factors is C, initially 1. All states in the
class of starting integers currently have the affine representation

  x=(3^J n + B)/C

with the same nonnegative B. On the class the denominator divides
the numerator. Updating one macro changes (C,J) to (f C,J+a) and
B to B for E or D, and to 3B+C for O. Confirming ordinary odd and
then halving requires exactly two original moves.

A node knows x modulo 5, called r, and h low binary digits s of x,
with 0<=h<=3. Its starting integers form a single congruence class
modulo M=5 C 2^h. Thus when n advances by M the current x advances
by 5*2^h*3^J. Since 3 is coprime to 2 and 5, increasing the class
modulus by a power of two reveals exactly the corresponding missing
binary digits and each refinement has equal relative cylinder mass.
Similarly a 5-way refinement when needed reveals the next digit
modulo 5 with equal mass. Cylinder mass here means 1/M, not an
assertion about independent events along a fixed integer orbit.

Use states (h,s,r), including h=0,s=0. Initial classes are n mod 5
with C=1, J=B=0. One transition is constructed as follows.

* First, if h=0 split by parity (factor 2), temporarily using h=1.
  Now write H,S for the resulting known precision and residue
  and b for the corresponding refinement factor (1 or 2).
* If S is even, use E. The child is (H-1,S/2,3r mod 5) with
  class-modulus factor b. If S is odd and r is nonzero, use O;
  its child is (H-1,(3S+1)/2 mod 2^(H-1),(9r+3) mod 5) with factor b.
  The mod 5 formulas use inverse(2)=3 modulo 5.
* Otherwise x is an odd multiple of 5. Refine to all residues T
  modulo 8 reducing to S modulo 2^H, requiring factor 2^(3-H).
  Let w=b*2^(3-H). For a rule with ordinary residues T in U,
  use O in that case: state (2,(3T+1)/2 mod 4,3), factor w.
  Otherwise use D. The binary residue remains known to precision
  3, now 5T modulo 8 (inverse(5)=5). The next digit x/5 modulo 5
  is uniform after the additional 5-way refinement. The five
  children (3,5T mod 8,v), v=0..4, all have factor 5w.

In each case the new class modulus has the required form 5 C' 2^h'.
For example, after resolving parity and inspecting all three digits,
the /5 quotient is odd and retains all three digits of precision:
no parity bit is sampled again. To see the exact 5-way split, before
division the progression step is 5*8*3^J; after dividing it is
8*3^J, invertible mod 5, while its low three bits vanish. The
binary case is equally exact: all progressions before a new digit
have an odd coefficient after their known power of two is removed.
Normalization after each /2 divides the progression step by two.
This proves both completeness and disjointness of the residue
children, including cases with no new sample (where factor=1).

## 2. State matrix and the cutoff exponent

For an edge e let d_e be its class-modulus factor, f_e its consumed
factor, and a_e its ordinary-odd flag. Its weight is 1/d_e.
All outgoing weights sum to 1, as each is a residue partition.
Use breadth-first order starting from the five r=0..4 roots,
using even branch then odd, ascending T, and ascending v in D.
The chosen rule has 42 states and an irreducible stochastic
transition matrix P. These properties, and the stationarity
calculation below, are finite exact comparisons in the replay.

The positive stationary vector has common denominator 1640 (full
integer vector in the replay and Lean file). Its E, O, D frequencies
are respectively 157/328, 141/328, 30/328. Therefore mean log(C)
increment is (298 log2 + 30 log5)/328 and mean J log3 increment
is 141 log3/328. The quotient is beta above. An exactly rational
linear solve, repeated across all 16 masks U subset {1,3,5,7},
produces their stationary frequencies. Each graph is checked
strongly connected; the balance equations are checked directly.
The alternate transition engine enumerates actual x residues
modulo 200, and checks the full labelled edge histogram.
Three- and four-macro tests independently enumerate starting
integer residue classes and compare joint state, C, J distributions.
The smallest quotient is for {3}, proved by disjoint rational
enclosures of logarithms, not by ordering floating approximations.
For comparison U empty and U all odd give respectively
(E,O,D)=(9/20,9/20,1/10) and (1/2,1/2,0).

## 3. Weighted counting and the honest integer cutoff

Suppose parameters theta, t, epsilon>0 and a positive vector V
satisfy, for all reachable states s,

  sum_{e from s} (1/d_e) 3^(a_e t) f_e^(-theta*t+epsilon)
                V_{end(e)} <= V_s.                              (1)

Give a node weight

  V_s / M * (3^J/C^theta)^t * C^epsilon.

The child-parent ratios are exactly the terms in (1), not
probabilities inferred from independence of successive states.
Stop each branch at its first C>=X. Each macro multiplies C
by at least two, so all stopped nodes are reached in at most L
macros, using at most 2L actual moves. At a terminal node
X<=C<5X and M=5 C 2^h<200X. Since M>=5X, its class has at most
one start in [X,2X), even though it need not contain any such start.
Total terminal weight is at most the mean of the five initial
V_s, by disjoint expansion of this finite tree and (1).

Consider a start which fails before the cutoff even to reach
H=X^theta. Since n>=X, success at H implies the stated success
at n^theta. The integer macro values at an unhit O satisfy

  (3x+1)/2 <= (3x/2)(1+1/(3H)).

Surviving E and D have their exact multipliers. The accumulated
extra factor is at most (1+1/(3H))^L<=3/2 for theta>=1/2:
2^(L/2)>=L for integral L>=4 (start at L=4 and use
sqrt(2)>=5/4>=(L+1)/L), and the binomial sum is bounded by
the geometric sum with ratio L/(3H)<=1/3. Hence the final value
is <= 3X * 3^J/C. If it remains greater than H, this gives

  3^J/C^theta >= (C/X)^(1-theta)/3 >= 1/3

for theta<=1. Each failed start therefore contributes a distinct
leaf of weight at least (min V)/(200*3^t) X^(-1+epsilon).
The count of failures is bounded by

  200 * 3^t * mean(V at roots)/(min V) * X^(1-epsilon).          (2)

This bound concerns **actual integers** in a finite shell; no
use was made of a heuristic Markov model on one integer orbit.

### Concrete certificates

For theta=61/100, use t=1/200, epsilon=1/250000, so the edge
f exponent is -1523/500000. Divide each of
  (997890901, 1003387460, 995109650)
by 10^9 for strict rational upper bounds on the E,O,D edge
multipliers in (1). The 42 integer V weights W61 are frozen in
replay.py and Core.lean. Their minimum is 10^9; root sum is
5050244172. With all denominators cleared by 40*10^9 the minimum
slack in (1) is 44454056754280. We have 3^(1/200)<1.01 by the
binomial inequality (1.01)^200>1+200/100=3. Formula (2) is <205
times the asserted power of X.

For theta=5/8, use t=1/25, epsilon=3/10000, so the f exponent is
-247/10000. Upper numerators over 10^9 are
  (983024992, 1027186752, 961026672).
The W625 weights have minimum 10^9 and root sum 5424386652;
minimum cleared slack is 1249767844632320. Since (21/20)^25
exceeds its first three binomial terms 1+25/20+300/400=3,
(2) is <230 times the stated power. The multiplier inequalities
are independently checked by direct integer powers and log
bounds. For rational x>=1, bound log x by the partial sum
2 sum_{k<m} z^(2k+1)/(2k+1), z=(x-1)/(x+1), and add the
geometric remainder upper bound 2 z^(2m+1)/((2m+1)(1-z^2)).
Use the sign reversal at 1/x for x below 1.

### Every theta>beta, without searching for weights

It suffices to take beta<theta<=1. For small eta>0 let the
edge log increment be g_e=a_e log3+(-theta+eta)log f_e.
Its stationary mean mu<0 by the definition of beta. Let
g_s=sum_e g_e/d_e. On the finite irreducible chain, solve
(I-P) u = g - mu*1. This is possible because the kernel of I-P
is exactly the constant vectors (use the maximum principle and
irreducibility), and its range is the stationary-mean-zero
hyperplane. For fixed u take V_s=1+t u_s>0 with t>0 small.
Expanding the left side of (1) minus V_s with epsilon=t eta gives
t(g_s+(P u)_s-u_s)+O(t^2)=t mu+O(t^2), uniformly over the finitely
many states. It is strictly negative for sufficiently small t.
Then (2) gives the desired power saving. This does not assert
that beta is a sharp lower barrier for reachable values.

## Boundary

The finite vectors, symbolic affine arithmetic and branch checks
are kernel-verified as specified in VERIFICATION.md. The comparison
of all policies, logarithmic bounds and larger literal tests are
reproducible integer/rational computations. The finite-residue
translation, weighted counting and arbitrary-theta argument are
paper proofs. The set of exceptions is not shown empty or proved
to reach 1. In particular, no new canonical Lean proof, verifier
attempt or official submission is claimed.
