# MO 134290: whole-line rigidity for the continuous Q equation

Personal research stage; no priority, official success, or general resolution claimed. The question considered here is the original continuous whole-line equation
```
f(x)=f(x-f(x-1))+f(x-f(x-2)),       x in R.          (Q)
```
Original: https://mathoverflow.net/questions/134290/the-functional-equation-of-hofstadters-q-sequence.
The previously cached Left to Solve target is reported as a different cubic-seed scalar check; its blob is not readable in this offline checkout. Prior held branches (ALGEBRAIC.md, SIGN.md) concern the cubic-seeded right extension and a one-signed tail with uniformly continuous derivative, respectively. This packet treats (Q), not the discrete Q sequence or that seeded causal extension. Personal PR #310 is known from the earlier Hofstadter-Q work by topic; its live text was not available in this offline window, and no claim of precedence over it is made.

## 1. A universal half-slope log correction

Suppose on either tail that f(x)/x tends to 1/2 and that g(x-1)-g(x) tends to zero, where g(x)=f(x)-x/2. In particular the increment hypothesis follows from f'(x) -> 1/2 if f is differentiable beyond a cutoff, by the mean value theorem. Then
```
             g(x) / log |x|  ->  3/(8 log 2).
```
The sign of the logarithmic term is **positive at both ends**, after subtracting x/2.

For s=+1 or -1 set F(t)=s f(s t), r(t)=F(t)-t/2 and t -> +infinity. The shifts in (Q) become s and 2s. Its arguments are
```
           A_j(t)=t/2+j*s/2-r(t-j*s),  j=1,2.
```
Expanding the linear parts yields exactly
```
 r(t)+(r(t-s)+r(t-2*s))/2 = 3*s/4 + r(A_1(t)) + r(A_2(t)).
```
Put u(t)=s r(t)=g(s t). By the unit increment hypothesis (the shifts +1 and +/-2 follow by translation and telescoping),
```
 u(t) = (u(A_1(t))+u(A_2(t)))/2 + 3/8 + e(t),     e(t) -> 0.
```
The error is exactly -s*(r(t-s)-r(t)+r(t-2*s)-r(t))/4. Also A_j(t)/t -> 1/2. Given 0<eta<1/2 and 0<epsilon<3/8, choose T so t>=T implies both A_j/t in [a,b]=[1/2-eta,1/2+eta] and |e(t)|<=epsilon. Expand the recursion to the first argument below T on every branch. The branches stop; every leaf belongs to [a*T,T] where u is bounded by continuity. Along each branch of N steps,
```
      log(t/T)/log(1/a) < N <= 1+log(t/T)/log(1/b).
```
This follows from the bounds on the terminal argument and on its parent, respectively. The recursion equals the expectation of its leaf value plus the sum of tolls on a path choosing each successor with probability 1/2. Sandwich the toll by 3/8 +/- epsilon, use the displayed depth bounds, divide by log t, and take eta,epsilon -> 0. No smoothness, sign, monotonicity or equal-spacing approximation of the arguments is needed in this proof.

**Finer dyadic form when the derivative has a rate.** Under the same half-slope hypothesis and f'(x)-1/2=O(|x|^(-delta)) with delta>0, Section 1 gives u=O(log t). The displacement of A_j from t/2 is O(log t); the mean value theorem in a fixed relative neighborhood of t/2 therefore gives
```
 u(t)-u(t/2) = 3/8 + O(t^(-delta) log t).
```
For H(t)=u(t)-(3/(8 log 2))*log t, telescoping H(2^n y) in n for y in [T,2T] converges uniformly to a continuous function whose values at T and 2T coincide. The tail of the telescoping series is O(t^(-delta) log t), so H(t)=P(log_2 t)+O(t^(-delta) log t), with continuous 1-periodic P, separately at each end. This does not assert a nonconstant periodic term or existence of a solution.

## 2. No nonzero continuous solution with semialgebraic tails

It suffices that for s=+/-1, each F_s(t)=s f(s t) is either eventually zero or asymptotic to c*t^q with c nonzero and q real; additionally, in the case c=1/2,q=1, the residual must either have a finite limit or be asymptotic to d*t^beta with d nonzero and 0<beta<1. In particular eventual semialgebraicity on both tails suffices by one-variable Puiseux expansions at infinity. The argument does not require that the compact middle of f be semialgebraic.

For a nonzero power tail q<1 both arguments are asymptotic to t and the quotient of the right-hand side by F_s(t) tends to 2. For c<0 and q>1 the arguments instead are asymptotic to |c|*t^q, so the right side has order t^(q*q), not t^q. For c<0 and q=1 equality of leading coefficients gives 1=2*(1-c), impossible. Thus every nonzero tail is inward-pointing (c>0) with q>=1. At large negative y, F_s(y)=-F_(-s)(-y)<=0, even if the opposite tail vanishes identically.

If c>0,q>1 or q=1,c>1, both arguments tend to negative infinity, which cannot give a positive F_s(t). If c=1,q=1, both arguments are o(t); their values under F_s are bounded above by O(1+max(0,argument)), since F_s grows linearly toward positive infinity, is bounded on compact intervals, and is nonpositive far to the left. The right side is then at most o(t), again a contradiction. The remaining case has 0<c<1,q=1 and demands c=1/2 as above. Use the exact balance for r in Section 1: if r has a finite limit, both sides have the same limit except for the nonzero constant 3*s/4. If r~d*t^beta, the leading balance gives 2d=2d*2^(-beta), also impossible. Hence both tails vanish identically. Vanishing on the left half-line already forces f=0 everywhere, extending in unit steps: both delayed values are zero, hence f(x)=2*f(x) on each step.

## 3. Either bounded or half-slope, for every global Lipschitz constant below one

If f has global Lipschitz constant L<1, at each end it is either bounded on that tail or
```
                 f(x)=x/2+O(log(2+|x|)).
```
No derivative assumption is used. More precisely, writing C=3*L^2, the unbounded case on the right occurs exactly when some f(y)>2C, and the unbounded case on the left exactly when some f(y)<-2C.

Let T(x)=x-f(x). The two shifted inner arguments differ from T(x) by at most L and 2L, so (Q) gives |f(x)-2f(T(x))|<=C. Also T is strictly increasing onto R, since for x>y, T(x)-T(y)>=(1-L)(x-y). If f(y)>2C, let y_1=T^(-1)(y); f(y_1)>=2*f(y)-C>f(y), so y_1-y=f(y_1)>0. For any z in [y,y_1], adding the two Lipschitz lower bounds from the ends gives
```
       2*f(z) >= f(y)+(1-L)*f(y_1) >= f(y) > 2C.
```
For such a z, use x_n=T^(-n)(z), q_n=f(x_n). Then x_n=x_(n-1)+q_n and |q_n-2q_(n-1)|<=C. In particular q_n>=C+2^n*(q_0-C), so q_n and x_n grow at least geometrically with a common positive prefactor for all z in the starting interval. Yet the increment of x_n-2q_n is 2q_(n-1)-q_n, of size at most C. The starting interval is compact, so |x_n-2q_n|<=O(1)+n C. The inverse images of [y,y_1] are exactly the consecutive intervals [T^(-n)y,T^(-(n+1))y], filling [y,infinity). The geometric bound makes n=O(log(2+x)) uniformly there. This proves the claimed asymptotic, and it also proves f(x)>=f(y)/2 for every x>=y. Applying the same argument to -f(-x), for which the doubled-argument error is unchanged, gives the left assertion including f(x)<=f(y)/2 for every x<=y if f(y)<-2C. Consequently for x>=0, f(x)>=min(-2C,2*f(0)); if the right trigger never occurs, f(x)<=2C as well. The reflected bounds treat the left. L=0 is trivial by the constant equation. Together these facts prove the full dichotomy, not merely a sequence-of-points result.

## 4. No nonzero bounded solution with global Lipschitz constant 27/50

In particular the elementary threshold 1/2 can be exceeded, without C^1 or a uniformly continuous derivative. If f is a bounded nonzero solution with Lipschitz constant at most L=27/50, take translations tending in absolute value to M=||f||_infinity at the origin and extract a locally uniform limit by Arzela-Ascoli. It still satisfies (Q): on any fixed compact interval all arguments lie in a bounded enlargement; the common Lipschitz constant controls errors from composing nearby arguments. It attains absolute value M at 0. Change the scale horizontally and vertically by M, obtaining |F|<=1 with |F(0)|=1, Lipschitz L, and two positive delays h and 2h with h=1/M. Below nothing uses the size of h.

At any x with d=|F(x)|>0, let s=sign F(x), let a_j=|F(x-jh)| and u_j=s F(x-F(x-jh)). Then u_1+u_2=d and u_j>=d-L a_j. In particular d<=L(a_1+a_2) and each a_j>=d/L-1. For d=1 the first level has a_j>=d_* =23/27, and whenever d>=d_* the next level has a_j>=a_* =421/729. Also for every j the slope deficit E_j=L a_j-d+u_j satisfies 0<=E_j<=2L-d. At a point at distance t in [0,a_j] from x in the direction of x-F(x-jh), the signed value is at most u_j+L(a_j-t)=d-Lt+E_j. This is the only local slope statement used.

Both predecessors of any x with d>=d_* must have **opposite signs**. Otherwise let epsilon be their common sign and move from x to x'=x+epsilon*(3/8). The predecessor amplitudes a'_j keep the same sign, and are at least a_* - L*(3/8) >=3/8 because a_* >= (1+L)*(3/8). Thus each new inner argument lies at distance a'_j-3/8 <= 1-3/8 from x. The signed sum would be at least 2d_*-2L*(1-3/8)>1 by the Lipschitz bound from x, contradicting |F(x')|<=1.

At x=0 call the positive and negative predecessor amplitudes a,b, and s=sign F(0). Move right by t=1/2 and call their new amplitudes a',b', whose signs do not change by the Lipschitz bound. Each predecessor is itself a point with d>=d_* and therefore has mixed-sign predecessors. Use its negative predecessor to get the right-directed slope bound above; t<=a_* makes it applicable. Thus, for each (c,c')=(a,a') or (b,b'),
```
                 c-c' >= L*t - 2L + c.
```
The shifted positive inner argument at t is t-a'<=0, because a>=(1+L)t and a'>=a-Lt. Its signed value is at least 1-L(a'-t). The shifted negative inner argument is t+b', whose increasing displacement from b is t+b'-b>0. At b the signed value was L*a-E, where E is the deficit of the positive predecessor's branch. Hence at t+b' it is at least L*a-E-L(t+b'-b). Combining the two lower bounds gives
```
 s F(t) >= 1-E+L(a-a'+b-b')
        >= 1 + 2 - 2L + (2t-4)L^2
         = 1 + 113/2500 > 1,
```
using E<=2L-1 and a+b>=1/L. Contradiction. The bound 27/50 is certified but not claimed optimal.

## Verification and limits

Core.lean checks the exact rational affine cancellations, normalized signed-Lipschitz inequalities and inverse-iteration algebra. It does not formalize Arzela-Ascoli, real Puiseux theory, or analytic limits. replay.py independently checks the numeric constants, algebra identities and finite envelopes using only exact fractions. Offline snapshots and verification commands are in SOURCES.md and verify.sh. None of the results decides the original unrestricted existence question, or the original cubic-seeded question, or the platform's registered Lean target. No network, Codex, PR or external computation was used.
