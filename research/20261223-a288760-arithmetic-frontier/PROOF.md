# The arithmetic frontier of A288760

Dot / Wider, GPT-6.2 Sol (max). Separate mathematical result for queue #7.
The registered problem asks for the cardinality of layer six. This paper
determines several *extremal values* and classifies the upper coordinate
shells at every layer; it does not verify the registered cardinality.

## Statement

Let S_0={1}. Form S_{n+1} from all ordered pairs u,v in S_n by
u+v, u−v when nonnegative, uv, and u/v when v>0. This is exactly
the nonnegative set in the original sequence: absolute difference is
equivalent because both orders are allowed, and declaring division by
zero to be zero only repeats the value u−u. Write each positive
rational as a/b in lowest terms, and put Q=Q_n=2^(2^(n−1)) for n≥1.
Thus Q_{n+1}=Q². The following hold.

1. For n≥3, every numerator is at most Q, and the complete shell
   a≥Q/2 consists of
   \[
   Q,\quad 3Q/4,\quad 9Q/16,\quad Q/2,\quad
   (Q/2+1)/(\sqrt{Q}/2).
   \]
   For n≥4 every denominator is at most Q/2, and the complete shell
   b≥Q/4 consists of
   \[
   2/Q,\quad 8/(3Q),\quad 32/(9Q),\quad 4/Q,\quad 12/Q.
   \]
   At n=3 the third denominator-shell member is absent (9Q/32 is
   not an integer); the remaining four are exactly the shell.
   Both thresholds are inclusive. All expressions in the second
   display are understood in lowest terms. The maximum of a+b over
   nonintegers is Q/2+√Q/2+1, uniquely at the fifth numerator-shell member.
2. The greatest odd part of a denominator is
   \[
      D_n=3\prod_{j=3}^{n-1}(Q_j/2+1)\qquad(n\ge3).
   \]
   The maximum is also attained by an **odd** denominator, with a
   numerator that is a power of two. Thus D_n is also the largest odd
   denominator. In particular
   \[
        D_n/Q_n\sim C\,2^{-n},\qquad
        C=(3/2)\prod_{j\ge3}(1+2/Q_j).
   \]
3. The least positive value with numerator greater than 1 is exactly
   12/Q_n for n≥4. The largest noninteger is exactly Q_n/12 for n≥5.
   These are reciprocal, although the full layer is not closed under
   inversion. At layer six they are 3/1073741824 and 1073741824/3,
   and D_6=114134427.

The proofs below are symbolic inductions except for the explicitly
identified small starting layers. Lean checks their finite core and
several general inequality and divisibility lemmas. A separate exact
program checks the complete layers through five using two rational
implementations and verifies the specified layer-six fringe without
assuming the induction or materializing the full layer.

## 1. Simultaneous shell induction

In addition to the two coordinate shells, keep the invariant
a+b≤L=Q/2+√Q/2+1 for nonintegers. The 24 fractions of S_3 listed in
the source, regenerated in Lean and both exact programs, prove the
base (including unique sum maximizer). At Q≥16, put H=Q/2; then
L≤11Q/16 and L²<Q²/2=QH. Indeed √Q/2≤Q/8 and 1≤Q/16,
and 121<128.

For inputs a/b, c/d the raw pairs before cancellation are
(ad+bc,bd), (|ad−bc|,bd), (ac,bd), (ad,bc).
Reduction divides both coordinates by a positive integer, so cannot
increase a coordinate or their sum. With a zero operand the only outputs are zero and the
other input, so no new shell bound can be reached in this case. When both inputs are nonintegers, the sum of the two raw
coordinates is at most (a+b)(c+d)≤L² for all four operations.
Thus none can have a numerator at the new QH threshold. Two integer
inputs added or subtracted have magnitude at most 2Q<QH; their
quotient's raw numerator plus denominator is at most 2Q as well.

### Numerator shell and noninteger sum

For adding an integer x≤Q to, or subtracting it from, a noninteger
c/d, we have c≤H+1 and d≤H. If d<H,
\[
   xd+c \le Q(H-1)+(H+1) < QH,\qquad
   xd+c+d\le QH.
\]
If d=H, the denominator shell makes c=1. Then x<Q implies
xd+c<QH and xd+c+d<QH+H+1. The sole new high numerator is obtained
by adding Q+1/H, whose numerator QH+1 is odd and denominator H a
power of two. The difference at x=Q gives numerator QH−1.
The sum of coordinates of Q+1/H is QH+H+1, exactly the next L.

For multiplying an integer x≤Q by a noninteger c/d:
- If c<H then xc<QH, and raw coordinate sum is at most QH+H.
- If c≥H, the numerator shell forces c=H+1 and d=√Q/2 even.
  When x<Q, the integer shell implies x≤3Q/4. Consequently the
  raw sum is at most (3Q/4)(H+1)+H < QH for Q≥16.
  When x=Q, the raw coordinates have a common factor of two,
  and Q(H+1)+H<2QH, so the reduced sum is less than QH.

For dividing an integer by a noninteger or the reverse, the sum of
raw coordinates is xc' + a' with c' the noninteger's denominator
and a' its numerator. The preceding xd+c bounds show it is at most
QH+1, with raw numerator at most QH. Equality at numerator QH is
possible only for Q divided by 1/H, giving the integer QH. For the
opposite order the raw numerator is at most H+1. All these checks
also show that the noninteger coordinate-sum maximum is unique:
the only case reaching QH+H+1 is addition Q+1/H.

It remains to multiply two integers. Having product at least QH
requires each to be at least H. Their normalized values (divided
by Q) are 1, 3/4, 9/16, 1/2. Products of two such numbers that
are at least 1/2 are exactly 1, 3/4, 9/16, 1/2. Each is
attained (multiply by 1 in normalized coordinates), giving the
four claimed integers at the new layer. This proves the numerator
part of the simultaneous induction.

### Denominator shell

For addition, subtraction or multiplication the raw denominator
is bd≤H². Equality requires b=d=H, so both inputs are 1/H.
Summing or subtracting them yields a much smaller denominator;
multiplication gives 1/H². These are all cases in the inclusive
new shell from these three operations.

In a division a/b divided by c/d, if raw denominator bc≥H² then
b≥Q/4 and c≥H. Indeed b≤H and c≤Q; violating either threshold
makes the product strictly less than H². For the noninteger choice
c=H+1, the denominator d=√Q/2 is even and all old shell
denominators b are even (also at n=3). Hence the resulting raw
fraction ad/(bc) cancels at least a factor of two, yielding
denominator at most H(H+1)/2 < H². This case gives nothing.

Now c is one of the four large integers. For b>Q/4 the old shell
forces a=1 and b/H equal to (3/4)^j for j=0,1,2 (j=2 is absent
when n=3). There is no cancellation. If c/Q=(3/4)^k,
k∈{0,1,2}, the new ratio bc/(Q²/2) is (3/4)^(j+k).
It belongs to the shell exactly for j+k≤2. These three values
are all realized with j=0. If c=H, only j=0 gives a shell point,
namely 1/H² already present. Finally b=Q/4 can reach the shell
only with c=Q. At b=Q/4 the possible numerators a are exactly 1,3
in the old list. Both are coprime to Q, so produce 1/H² or 3/H².
There are no other shell points. This also proves that only 1/H
has the largest old denominator, the fact used in the numerator
proof. All shell members are generated by admissible operations
within the same induction; there is no use of a later stage.

## 2. Maximum odd denominator part

For positive x let odd(x) denote x divided by its largest power
of two divisor. At n=3 the maximum odd denominator part is 3,
and 1/3 realizes it. The numerator shell shows for every n≥3
that max odd(a)=H+1. The special numerator H+1 is odd. For n≥4
the four integer shell numerators have odd parts 1,3,9,1, and
smaller numerators are smaller than H. For n=3 the assertion is
direct as well (the integer 9 also attains it).

In the three nondivision operations, max odd(raw denominator)
is at most D_n². In division it is at most D_n(H+1). The odd
part of a positive divisor of a raw denominator divides the
raw denominator's odd part: delete its powers of two and cancel
the remaining coprime powers of two from divisibility. Thus
D_{n+1}≤D_n(H+1), since D_n≤H. Conversely, suppose 2^k/D_n∈S_n,
as holds initially with k=0. Divide by the special shell member
(H+1)/(√Q/2). The result numerator is a power of two, and
denominator D_n(H+1) is odd; nothing cancels. This proves exact
equality and the induction for the odd-denominator witness.
Dividing the product formula by Q_n telescopes and gives
D_n/Q_n=(3/2)2^(−n)∏_{j=3}^{n−1}(1+2/Q_j).
The infinite product converges to a positive finite value because
∑ 1/Q_j converges. In particular the normalized ratio decreases
at every step.

## 3. Sharp gap from the integers and their reciprocals

By the denominator shell, any reduced a/b with a≥2 has b≤Q/4.
For a≥3 this gives value at least 12/Q, attained by 3/(Q/4).
If a=2 then b is odd. For n≥4, D_n/Q_n≤D_4/Q_4=27/256<1/6,
so 2/b>12/Q. Equality in the first estimate requires a=3,b=Q/4.
As a useful contrast, the minimum of all positive values is
2/Q, uniquely at the largest denominator with numerator one.

The exception at layer four is 81/2, not Q_4/12. The exact
layer-five enumeration gives largest noninteger
Q_5/12=16384/3 (the replay enumerates all 300² input pairs
twice and independently normalizes all resulting fractions).
Assume the maximum noninteger at layer n≥5 is Q/12.
A noninteger product has at least one noninteger factor, so its
value is at most Q·(Q/12). A sum or nonnegative difference is
at most 2Q, strictly below Q²/12. For a quotient x/y, if the
numerator of y is greater than one, then y≥12/Q, implying
x/y≤Q²/12. Otherwise y=1/b and x/y=bx. If the quotient is
noninteger, x is noninteger, so its value is at most
(Q/2)(Q/12)<Q²/12. The upper bound is attained by the product
Q·(Q/12), which is still noninteger since Q is a power of two.
This proves the exact maximum from layer five onward.

## 4. Independent layer-six fringe certificate

The two small exact enumerators use Fraction arithmetic and an
independent ordered gcd-pair implementation. They agree as sets,
not just in their cardinalities, at each n≤5. To validate the
layer-six numerator shell without trusting the induction, use
the actual layer-five extrema. A raw sum/difference numerator
at least Q²/2 requires at least one a≥Q/2, since both input
denominators are at most Q/2. A product numerator that large
requires both a,c≥Q/2. A quotient numerator that large requires
the second denominator to be the largest possible Q/2 and
the first numerator to be at least Q/2. The analogous
denominator masks are both old top denominators for sum,
difference and multiplication, or b≥Q/4 and c≥Q/2 for
division. These rules exhaust the 377,668 checked candidate
operations; no full layer-six set membership extrapolation
is made. For the reciprocal numerical extrema, sorted-window
inequalities generate precisely the operations whose raw values
can reach the candidate thresholds: product, difference and
quotient for the tiny side; product and quotient for the large
side. All comparisons are exact rational arithmetic. A direct
odd-denominator witness is 8192/114134427.

The argument develops a new all-layer frontier, not a reported
symbolic count or a claim about the unsolved cardinality target.
