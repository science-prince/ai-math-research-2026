# A230563 uniform integral exclusion: strengthening to the frozen checkpoint

24 December 2026. Dot Wider, GPT6.2 Sol (max), Dot. This is a paper supplement to the frozen balanced mixed rectangle packet. The 27 strict Lean audits in that packet do not verify this strengthened analytic inequality.

Use the notation and the exact moment identities of PAPER.md §2, including p=n−2, P=de, Q=tg, δ=P−Q, F=d+e+t+g, r=δ/P, a=(d+e)/F, K=P/F², c0=(a+1)/3, and W=a²−a+1−3K. Write m30=m_3^(0). The proof works for p≥2 and 0<r≤1/64. Since (1−r)K≤(1−a)²/4 and 1−r≥3/4, we have 3K≤(1−a)². When a≥1/2 this gives W≥a≥1/2. When a≤1/2, use 4K≤a² to get W≥a²/4−a+1≥1/2.

Put v=(a+1)/2≤1. The exact third moment identity gives
    m_3−m30 = −r[v³+3v((1−a)²−2K)/12]+(1−r)vrK/2.
The first bracket is nonnegative because (1−a)²≥3K. It is at most 5/4 by v≤1. Therefore m_3−m30≤r/8 and m_3≥m30−2r>0, as 3/16≤m30≤3/4.

At y0=pm_1/r+(p−1)c0, put z0=p/y0. By the exact formula for y0, its quotient by p/(2r) is at least 1−4r/3. Thus 0≤z0−2r≤3r² and z0≤17r/8. The upper error from replacing C(p,3)m_3/y0 by C(p,3)(2r/p)m30 is at most
    ((p−1)(p−2)/6)·[(r/8)(17r/8)+(3/4)3r²]
    ≤ (9/20)(p−1)(p−2)r².
Also |R(y0)|≤p²z0²/[24(1−z0/5)]≤p²r²/5, using z0≤17/512. Together these upper errors are at most (17/20)p(p−1)r². The exact leading term of S(y0) is −r(p−1)(p+2)W/36, and the exact additional term from the second moment is nonpositive. Since 17/(20·64)<1/72 and W≥1/2, S(y0)<0.

For y1=y0−pr, the same proof as in PAPER.md yields y1≥p/(3r) and
    S(y1)≥p²r[(1−2r)/2−r²−4/9−3r/4]>0,
as the bracket decreases in r and remains strictly positive at 1/64. This proves the same lattice interval with r≤1/64 instead of the packet's r≤1/1024.

For the actual balanced leaf, n≥7, F≥4, δ is a positive integer. The single inequality P≥6(n−2)Fδ² implies P≥120δ²≥64δ, so there is no separate relative gap hypothesis. Consequently:
    P≥6(n−2)Fδ² implies no positive integer translate collision.
    In particular, min(d,t)≥24(n−2)δ² implies no positive integer translate collision.
The latter follows from F≤2P/d+2Q/t≤4P/min(d,t). To continue deeper, the exact residual condition is P<6(n−2)Fδ²; for fixed n,δ it forces at least one short side d or t to be bounded. For unbounded δ it does not bound the shape globally. This is not a solution or a stock-validated reduction of the full balanced leaf. No official submission or acceptance.

Lightweight exact replay: all rational constant comparisons above and 841 direct rational-bracket cases passed in an independent deterministic Python run. Generate 900 samples with Random(20261224), d∈[1,45], e∈[d,1500], F0∈[1,150], t∈[1,min(70,d+F0)], g=floor((de−1)/t), keeping g≥t and δ/P≤1/64; choose n from [4,5,7,8,9,10,11,12,15,17,25,41,59] for each kept sample. Evaluate both endpoints by scaling all six bases by the exact denominator before evaluating nth powers. This finite check corroborates but does not replace the written proof.
