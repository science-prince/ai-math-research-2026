# Exact binary-run lift and the Mersenne boundary root

2026-12-31, dot + GPT-6.2 Sol (max), Wider. This is a signed-integer local theorem supplementing BoundaryBridge.md. It is not a global zero exclusion, a proof of any whole registered leaf, or a Lean/stock result. The dyadic period, low XOR splitting, short return patterns and the earlier fixed-point construction retain the original authors' attributions in BoundaryBridge.md.

## 1. Setup and affine XOR lemma

Let a(0)=0, a(1)=1 and a(i)=(a(i−1) XOR i)−a(i−2), with signed infinite-two's-complement XOR. Extend uniquely backwards; a(−2)=a(−1)=0. For M a power of two at least 128, B=3M u a positive boundary, N=B/M and X=a(B)/M, Y=(a(B+1)−1)/M, write W_i=(a(B+i)−a(i))/M. Then W_0=X, W_1=Y. All reference values from −13 through 36 have absolute value less than 128. With q_i=floor(a(i−1)/M) and tau_i=floor(i/M), the exact quotient recurrence for any synthetic or actual normalized pair is

    W_i = ((W_(i−1)+q_i) XOR (N+tau_i)) − (q_i XOR tau_i) − W_(i−2).

Here q_i=0 or −1 and tau_i=0 or −1 in the window. The recurrence reverses by solving for W_(i−2). The inputs X,Y can be arbitrary signed integers when evaluating the local maps; only the separately computed orbit states in BoundaryGate32.md are actual.

For s>=1, put S=2^s and R=S/2. For any integer mask m (including negative ones),
- z XOR m ≡ z+m (mod S) for every signed z iff m≡0 (mod R).
- z XOR m ≡ −z+m (mod S) for every signed z iff m≡−1 (mod R).

Indeed z XOR m ≡ z+m−2(z AND m) (mod S), which is interpreted on the two low s-bit residues and thus valid on signed integers. The plus statement is equivalent to z AND m≡0 modulo R for all z and the minus statement to z AND m≡z modulo R for all z. Testing z=R−1 makes each lower-mask condition necessary and the condition plainly suffices. For a putative arbitrary affine slope, z=0 fixes the constant m modulo S and z=1 fixes the slope to +1 or −1. At s=1 the two residues modulo R=1 and the two slopes modulo 2 coincide; neither a nontrivial tail assumption nor a distinction of signs is required. The high mask bit is free.

## 2. Run lift for both true phase-zero roots

Let L=2^r, r>=0. Compare data (N,X,Y) and (N',X',Y') with respective entries congruent modulo L. Let m=floor(N/L), m'=floor(N'/L). Suppose m,m' have the same residue modulo 2^(s−1), and this common residue is 0 or −1. For j=36 all integers N,N' are allowed and r=0 is allowed. For j=−12 assume additionally r>=1 and N,N' odd. Then

    W_j(N',X',Y') − W_j(N,X,Y) ≡ X'−X (mod 2^(r+s)).        (1)

Proof. By modular compatibility of signed XOR and addition, the two local words agree mod L at every step forward and backward. Split each XOR at L. For j=36 all operative tau_i=0. For j=−12 an odd N has residue at least 1 modulo L, so floor((N−1)/L)=floor(N/L), and likewise for N'. Thus the high masks are m,m' at every operative step, including the two steps across index zero. The exact low XOR parts cancel after subtraction, regardless of q_i and the signed high quotient of W_(i−1)+q_i. Write D_i=(W'_i−W_i)/L. The affine XOR lemma gives

    D_i ≡ epsilon D_(i−1) − D_(i−2) + (m'−m) (mod 2^s),

with one common slope epsilon. This holds through reverse steps too. For epsilon=+1 subtract the constant m'−m to obtain the homogeneous period-six recurrence. For epsilon=−1, add the consecutive equations or subtract (m'−m)/3 modulo 2^s to get period three (3 is a unit). Hence D_j≡D_0 at either multiple-of-six offset, proving (1).

For positive odd N the earlier fixed-point construction gives the exact unique root rho_j(N,Y). For purposes of the comparison we can also use a negative mask in the auxiliary signed local problem: rho_36 exists uniquely for every signed N, and rho_−12 for every signed odd N. Here is an elementary extension. Set Phi(x)=x−W_j(N,x,Y). Splitting at 2^v with N,N fixed, the modulo-two high difference obeys the same period-three response (the affine lemma for s=1 works even if tau changes the high mask when v=0). Thus Phi gains one digit when x is perturbed by a multiple of 2^v. At a sufficiently large R0=2^v0, both operative masked indices N+tau_i have the same constant high quotient 0 or −1; in the negative-offset assertion N is odd, so this is true even at N=±1. XOR with that high quotient is exactly affine over the integers, with slope +1 or −1. Therefore Phi is exactly R0-periodic in x and also in Y, by the period-six/three response to initial differences. Starting at zero and iterating gains one bit from the previous iterate until the iterates agree modulo R0, at which point the next evaluation is the same integer. The gain also proves uniqueness of a solution for W_j=0 modulo each power of two (each new digit is forced). This justifies using signed auxiliary roots without applying the true orbit outside its original domain.

Apply (1) using X'=X equal to the old root. Uniqueness modulo 2^(r+s) gives the uniform root congruence

    rho_j(N',Y') ≡ rho_j(N,Y) (mod 2^(r+s)).                 (2)

In particular, changing Y alone by a multiple of 2^r preserves the root modulo 2^(r+2) for either offset and r>=1, since m=m' and every one-bit residue is an extreme. For +36 this also holds at r=0. If N,N' also vary, it suffices in that two-digit result to keep N'≡N modulo 2^(r+1). Much longer gains follow when the mask beyond the first r bits has a longer common run.

Concrete asymmetric templates for +36:
- N≡−1 modulo 2^t, t>=1: compare to mask −1 with r=0,s=t+1; rho_36(N,Y)≡4 modulo 2^(t+1), independent of Y.
- N≡1 modulo 2^t, t>=1: compare to mask 1 with r=1,s=t, Y'=Y; rho_36(N,Y)≡4(−1)^Y modulo 2^(t+1).

For mask −1, the local maps are −z−1 or −z+1 and the length-36 response below gives the exact root 4. Mask 1 flips only the last bit, so its Phi is exactly 2-periodic in Y. From x=4 with Y=0 or1, the length-36 local evaluation is respectively 0 or8, giving roots 4 and −4. These are necessary conditions on actual orbit states when those masks apply, not assertions that the actual sequence takes either normalized value.

## 3. Exact +36 root for every Mersenne mask, not just a residue

For L=2^t>=8 and N=L−1, with y=Y mod L in [0,L),

    rho_36(N,Y) = 4+4L   if y=L−5,
                  4−4L   if y=L−3 or y=L−1,
                  4      otherwise.                         (3)

Here is a finite symbolic proof uniform in L. The Phi map is exactly L-periodic in both initial registers because the high mask quotient is zero. Equation (2), or direct reduction of XOR to the complement in its low t bits, shows the root is 4 modulo L. It suffices to evaluate Phi on X=4,Y=y.

Let f_i=1 if a(i−1)<0 and 0 otherwise. For 2<=i<=36 their exact word is
    00111000110000111000110000111111000 .
For a signed z, the identity with all low t bits flipped is
    (z XOR (L−1))=(2 floor(z/L)+1)L−1−z.
Write W_i=A_i y + B_i L + C_i. Seed A_0=0,A_1=1, B_0=B_1=0, C_0=4,C_1=0. Then
    A_i=−A_(i−1)−A_(i−2),
    C_i=−C_(i−1)−C_(i−2)+2f_i−1,
    B_i=B_(i−1)−B_(i−2)+1+2 floor((A_(i−1)y+C_(i−1)−f_i)/L).
The first two are completely independent of L, with A_i=(0,1,−1) repeated and C_36=0. The C word is
    4,0,−5,4,2,−5,4,0,−5,4,2,−5,2,2,−5,2,4,−5,2,2,−5,2,4,−5,0,4,−5,0,6,−5,0,6,−5,0,4,−5,0.
For A_(i−1)=1 the constants v=C_(i−1)−f_i lie in [0,5]; for A_(i−1)=−1 they are −6 or −5; and for A_(i−1)=0 they lie in [−1,4]. Put d=L−y in [1,L]. For these three cases the floor equals [d<=v], −1−[d<=−v−1], or −[v<0], respectively. These identities are exact for all L>=8. The response weights for B_36 are h_(36−i) with h=(1,1,0,−1,−1,0) periodically. Summing the 35 terms with the displayed f,C lists gives zero constant term and coefficient sums −4,+4,−4,+4,+4,−4 at thresholds d<=0,1,2,3,4,5 respectively. Therefore B_36 is +4 at d=1,3, is −4 at d=5, and is zero otherwise. Since A_36=C_36=0, Phi(4,y)=4−B_36 L, proving (3). L=2 or4 is outside (3); for mask 1 the separate formula above applies, and for mask 3 direct period-four root values in Y order are (4,−12,4,4).

For the actual boundary N=3u, a positive Mersenne N must have even t (hence (3) directly applies at t>=4). Formula (3) reduces the +36 hypothesis on those boundaries to a comparison with three explicit possible normalized x values. It does not determine the actual x register.

## 4. Separate checks

RunLiftAudit.py uses signed Python integers, a direct branch with the signed-reference q and tau, and exact fixed-point iteration. RunLiftAudit.js independently uses explicit signed Boolean branch maps and lifts one candidate bit at a time before taking its final integer representative. The audit logs report real executions: Python 1,016 affine iff cases, 12,288 paired run/roots and 8,232 Mersenne cases; JavaScript 504 slope cases, 9,000 paired run checks, 1,500 root checks and 4,130 Mersenne cases including width 512. Both include signs and r=0 (positive offset only). These finite checks supplement the symbolic proof; they are not the proof of its all-parameter claims.
