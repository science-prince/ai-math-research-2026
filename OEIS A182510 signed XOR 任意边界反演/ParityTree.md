# Parity-tree lift: very small explicit periodic coverings of actual zeros

2026-12-31, dot + GPT-6.2 Sol (max), Wider. This is a proved counting consequence of the earlier dyadic period and phase parity theorem, with explicit previously validated parity data. It bounds actual zero densities; it does not prove zero density, that there are exactly eight zeros, or any infinite phase-nonvanishing lemma.

## The counting lemma

For a phase p modulo 3 let C_p(w) be the number of residues 0<=n<P_w=3·2^w satisfying n≡p (mod 3) and a(n)≡0 (mod 2^w). We may restrict to any fixed collection of residue classes whose modulus divides P_w, retaining that restriction at higher w. In particular, we can impose any of the three R3.H2.R1 phase-residue lists after w>=21 (ignoring its lower bound on n only enlarges the count).

Each residue n modulo P_l has exactly two lifts n,n+P_l modulo P_(l+1), of the same phase. If the residue did not survive width l, neither lift can survive width l+1. At a surviving residue the entire new test is the bit l; the two bits differ by s_l[p] by the established exact half-period shift. Thus:
- if s_l[p]=1, exactly one of the two lifts survives;
- if s_l[p]=0, there are either zero or two survivors.

Consequently for w<=W and T_p=Σ_(l=w)^(W−1) s_l[p], an ordinary integer sum,

    C_p(W) <= C_p(w) · 2^(W−w−T_p).

The resulting modular superset has period P_W, so the upper natural density of actual zeros (or actual zeros in the restricted phase sets) is at most

    (1/3) Σ_p C_p(w) / 2^(w+T_p).                           (1)

This uses no independence model, equidistribution, assumption that all survivors are realizable zeros, or count of an astronomical finite prefix. Every actual zero lies in its corresponding modular superset. The unbounded claim is the upper density bound for the infinite natural sequence, not a claim about spacing or the largest zero. More generally, the same survivor count bounds the number in any block of P_W consecutive indices, because the covering is exactly periodic even though the actual zero set need not be. Restricted counts concern the R3.H2.R1 candidate residues only; they do not cover every zero by themselves.

For a fixed valuation k and one specified offset j, the same argument applies to the positive odd u classes by writing n=3·2^k u+j. At precision l>=k+1, each allowed odd multiplier class has the two lifts u,u+2^(l−k), which change n by P_l and retain k and its phase. Thus every bit with s_l[phase(j)]=1 halves the upper bound on the remaining fraction of positive odd multipliers, whether or not the positions of the surviving classes at the larger scales are computed.

## Exact arithmetic using 513 previously checked triples

The digest 950f267690d4a55a05e2191587689432cfc5e3f65c518aed2f5eaabf3b410b65 in ParityPoly.log belongs to the two already independently executed polynomial parity-fold calculations. This packet uses that full list, rather than re-counting its computation as new. Strings representing triples use digit s[0]+2s[1]+4s[2]. At W=513 the seed widths and exact density bounds are as follows:

| Seed width w | Set | C_0,C_1,C_2 | T_0,T_1,T_2 | Exact bound |
|---|---|---|---|---|
| 26 | all actual zeros | 60,10,96 | 237,244,222 | 402660874 / (3·2^270) |
| 26 | three R3.H2.R1 sets | 22,10,24 | 237,244,222 | 100666122 / (3·2^270) |
| 34 | all actual zeros | 160,34,160 | 234,240,217 | 1342187554 / (3·2^274) |
| 34 | three R3.H2.R1 sets | 50,34,40 | 234,240,217 | 335547554 / (3·2^274) |

All widths 26 results use the two independently verified GlobalSieve implementations from BitParallel.log; their full residue digest is ac3ecb1740e5eece84978b16b3bc07f1966c6a5ffec18f56de08a4bcb28ff093. In particular the upper natural density of actual zeros is unconditionally at most about 7.074885e−74 using that seed. Width 34 (one new exact full-period seed calculation, see GlobalSweep34.log and GlobalSweep34.md) gives the stronger bound about 1.473918e−74 for actual zeros, and about 3.684801e−75 for their intersection with the three precise residue sets. The exact fractions are the results; decimals are rounded upward here for readability. No zero density conclusion is implied by one fixed W=513. If eventually shown that each relevant phase sees infinitely many ones in s_l, the same lemma would give zero density, not finiteness.

ParityTree.py reads the recorded triples from ParityPoly.log and independently recounts the available seed residue lists and exact fractions; it also checks that the new scalar sweep reproduces the width 26 frozen digest. No Lean/stock run or official solution submission.
