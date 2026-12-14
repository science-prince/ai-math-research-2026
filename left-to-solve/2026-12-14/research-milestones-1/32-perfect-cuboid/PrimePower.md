# A 3/5-exponent obstruction for primitive perfect cuboids

14 December 2026. Related to [MO 141744](https://mathoverflow.net/questions/141744) and its [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-141744.lean). This is a necessary condition, not the asserted nonexistence. No priority or optimality claim is made.

**Theorem.** Suppose a rectangular box has positive integer edges, integer face diagonals and an integer body diagonal, and its three edges have gcd 1. For any one edge a let g=gcd(2,a) and X=a/g. If p is prime, P=p^i with i≥1, X=P Q and p∤Q, then

    P⁴ < 68 Q⁶,    equivalently    P¹⁰ < 68 X⁶.

In particular P < 68^(1/10) X^(3/5). No finite computation, factor tables or bounds on the size of the cuboid are required.

## 1. Three complementary divisors

Call the remaining edges r<s, and let t²=r²+s². Equality r=s is impossible by irrationality of √2. For each y=r,s,t the hypotenuse h_y with h_y²=a²+y² exists. The three gaps

    b=(h_r−r)/g,   c=(h_s−s)/g,   z=(h_t−t)/g

are positive integers (if g=2, reduce the square identity modulo 2). Set u=2r/g, v=2s/g, w=2t/g. Then

    b(b+u)=c(c+v)=z(z+w)=X²,   u²+v²=w²,
    0<z<c<b<X,    c²<2z².

Indeed b,c,z decrease as u,v,w increase. Also cv<zw by subtraction, and w²<2v². Below b,c,z always denote these gaps, not the original edges.

Suppose for contradiction that

    P⁴ ≥ 68 Q⁶.                                                   (1)

In particular P⁴≥16Q⁶ and P²≥4Q³>2Q². Since p divides a and p does not divide 2/g, at most one of u,v,w is divisible by p: any two force the third by the right-triangle identity, contradicting primitivity. If p∤u, the two factors b,b+u cannot both be divisible by p. As b<X<P², necessarily P² divides b+u and b divides Q². Similarly for the other gaps.

Pick one possible exceptional gap e∈{b,c,z}; the two others divide Q². Put H=gcd(e,P²). Then H is a power of p and all three gaps divide H Q². Define integers

    B=H Q²/b,    C=H Q²/c,    Z=H Q²/z,
    D=b²+c²−z²,  K=B²+C²−Z².

Substitute u=X²/b−b and its companions into u²+v²=w². Expansion gives

    K P⁴ + H² D = 2P²Q² H².                                      (2)

Because 0<D<2b²<2P²Q², K is a positive integer. Hence

    K P² < 2Q² H²,   P⁴ < 4Q⁴ H⁴,    1≤K<H²,   H>1.               (3)

## 2. The exceptional valuation

Let F=min(H,P²/H). These are powers of p, so F divides H and P. If H divides P, (2) gives P² dividing D; if P divides H, it gives (P²/H)² dividing D. Thus F² divides D in both cases.

If e=b, write U=Q²/c and V=Q²/z. Because F divides b, F² divides c²−z². Multiplying by (UV)² and cancelling Q⁴ shows F² divides V²−U², as gcd(F,Q)=1. By K>0,

    H²F² ≤ H²(V²−U²) < B² ≤ Q⁴.

For e=c exchange b and c in this calculation. For e=z write U=Q²/b, V=Q²/c; the same cancellation with a plus sign shows F² divides U²+V². As H≤z<c<b,

    H²F² ≤ H²(U²+V²) < 2Q⁴.

Consequently F=P²/H is impossible by (1). We have **H divides P and P² divides D**, and F=H in the divisibilities just obtained.

If e=b, divide V and U by their gcd to obtain coprime x>y>0. Then x²<2y², xy divides Q² and H² divides x²−y². Since x,y are p-units, for odd p all of this p-power divides one of x±y. For p=2 one of x±y has valuation exactly one. In either case H²≤2(x+y). Since 2x<3y,

    H⁴ ≤ 4(x+y)² = 16xy+4(x−y)² < 17xy ≤ 17Q².

By (3) this contradicts (1). We need only consider e=c or e=z.

## 3. Two linked scales

In either remaining case write

    U=Q²/b,  M=P/H,  T=D/P²,  L=c²−z²>0.

Introduce V,W,A as follows:

    e=c:   V=Q²/z,   W=C,   A=V²−U²,   W²=H² A+K;
    e=z:   V=Q²/c,   W=Z,   A=V²+U²,   W²=H² A−K.

The valuation argument gives H² dividing A and hence H²≤A. Also W divides Q² because W=Q²/(e/H); in particular W is coprime to H. As U<V, c²<2z² and K<H², we have

    H≤c,   H² c² ≤ A c² < 2Q⁴,    H² A < 2 W².                    (4)

Dividing (2) by H²P² gives

    KM²+T=2Q²,      T P²=b²+L,       T P² U²<2Q⁴.                 (5)

The last inequality follows from D<2b². Next, K>0 gives L Q⁴ < U²c²z² < U²c⁴. Multiplying through by A² and using (4) yields

    L H⁴ ≤ L A² < 4 U² Q⁴.                                        (6)

Also H⁴ < 4 U² Q³: if c≥Q use L≥c and (6); if c<Q, then Q⁴<U²c³, and H⁴≤c⁴<Q⁴<U²Q³.

## 4. First integer residue

The exact equalities (5) give

    0 < 4 T U² P² − K² M⁴ = 4 L U² + 4 T Q² − T² < 4 L U² + 4 T Q².  (7)

Indeed KM²=2Q²−T and T P² U²=Q⁴+LU². Positivity follows from 0<T≤2Q². The smaller of P²,M⁴ divides the left-hand side because P and M are powers of p.

If H does not divide M then M divides H, hence M⁴ divides P². Thus M⁴<4LU²+4TQ². Multiplying by H⁴ and using (6) and H⁴<4U²Q³ gives

    P⁴ < 16 U⁴ Q⁴ + 16 T U² Q⁵.

The first term is less than P⁴/4 since P⁴U⁴<4Q⁸ and P⁸≥256Q¹²; the second is less than P⁴/2 since T P² U²<2Q⁴ and P⁶≥64Q⁹. This is impossible.

Therefore M=H N, where N is another power of p. Now P² divides M⁴ and dividing (7) by P² shows

    K² N² < 4 T U²,    P² < 4 L U² + 4 T Q².

By (5) and P⁴≥16Q⁶, we have 8TQ²<P². Hence **P²<8LU²**. Combining this with (6) gives

    P² A² < 32 U⁴ Q⁴.                                               (8)

## 5. Second integer residue

There are two further consequences. First N divides H: if N≥H then H⁴≤M²≤2Q², contradicting (1) and (3). Second 4U²<H²: otherwise P²<2Q²H²≤8Q²U² by (3), so P⁴<16Q⁶ by (5).

Put J=K²N². We have 0<J<4TU²<TA. By multiplying (5) by K,

    2K Q² = H² J + T K.

In the e=z case, adding TW² gives H²(J+TA). In the e=c case, subtracting 2KQ² from TW² gives H²(TA−J). In either case, W divides the resulting expression since W divides Q². Cancelling H² is legitimate. Furthermore N² divides J and also A, since N divides H. Since gcd(W,N)=1, this gives a *product* divisor of a positive quantity:

    e=z:   N² W divides J+TA;        e=c:   N² W divides TA−J.

Both quantities are strictly less than 2TA. Squaring N²W<2TA and using H²A<2W² gives N⁴H²<8T² A. As H²≤A and P=H²N,

    P⁴=N⁴H⁸ < 8 T² A⁴,    P² < 3 T A².

Multiplying the latter by P² and using (8),

    P⁴ < 96 T U⁴ Q⁴.

Finally multiply by P⁴. By (5), both T P² U² and P² U² are less than 2Q⁴, so P⁸<384 Q¹², contrary to (1). This proves the theorem.

**Scope.** The result excludes a family of factorizations of every normalized primitive edge. It says nothing about a general box obtained by arbitrary common scaling without first dividing out its common factor. It does not eliminate every surviving candidate.
