# One complete literal sweep and global seed levels 26–34

2026-12-31, dot + GPT-6.2 Sol (max), Wider. This is a finite integer exclusion and a global modular filter, not a proof that no further zero exists, not a solved registered leaf, and not a Lean/stock check. This new full-prefix run is a single independent scalar implementation; the segmented calculations in BoundaryGate32.md separately agree on their 570 common low-residue probes but are not a second verification of this entire prefix.

## Literal integer sweep

GlobalSweep34.c iterates the original recurrence from a(−2)=a(−1)=0; the signed reversible definitions give a(0)=0,a(1)=1 as usual. C's unsigned 128-bit operations mean exact residues modulo 2^128. The canonical low 128 bits of signed integers commute both with signed XOR (infinite two's complement) and subtraction. Thus induction identifies this machine word with the signed mathematical term's residue, without any signed reinterpretation, overflow assumption or sign guessing.

To certify integer zeros, write delta_n=(a(n−1) XOR n)−a(n−1) with |delta_n|<=n for nonnegative masks n, since only the set mask bits flip. The homogeneous recurrence h_n=h_(n−1)−h_(n−2) has period six and unit-magnitude bounded response. Variation of constants therefore gives |a(n)|<=n(n+1)/2. At N=3·2^33−1=25,769,803,775 the bound is 9·2^65−3·2^32<2^69<2^127, so in this entire prefix the 128-bit residue is zero exactly when the true signed integer is zero. The program only invokes the full 128-bit zero check when the low 25 bits are zero; every integer zero passes that necessary test. The bounded scan completed EXIT0 in 63.59 s and found only [0,6,11,23,36,42,48,54], through N inclusive. Previously the exact prefix reached 2^28; this finite bound is just under 96 times as long, not an asserted theorem beyond N.

## Complete modular sets via half-period lift

For width w, scan the first half [0,P_(w−1)) of its true period P_w, P_l=3·2^l. A possible class in either half must have its low w−1 bits zero in the first half. The program records every such first-half index and the w−1 bit, then the Python collector uses the proven half-period phase shift s_(w−1)[p] to decide the two children exactly. Thus the complete set modulo P_w is determined even in the unscanned second half of the largest period. This second-half inference is purely modular; only the exact integer scan's first-half prefix is claimed to have been directly tested for integer zero. All w from 26 through 34 fit one run through P_33−1.

Width 26 reproduced the frozen old digest and counts exactly. At width 34 the global period is 51,539,607,552 with 354 surviving residue classes, by phase (160,34,160); its compact JSON SHA256 is 6f45b2e0ce8ed73c62570e2604c855a57e5c1211d9e1890c4babaf6efa5fadcb. Its precise intersections with the R3.H2.R1 phase residue classes have counts (50,34,40); in particular phase one does not close at this width. Every w count, the complete new width-34 list, and phase-one lists for widths 33–34 are preserved in GlobalSweep34.log. Tested modular widths 27–34 are new whole-period certificates; none settles an infinite leaf.

Reproduce from this directory using the archived parity word:

    cc -O3 -std=c11 GlobalSweep34.c -o /tmp/a182510-global-sweep
    triples="$(awk '/^TRIPLES /{print $2; exit}' ParityPoly.log)"
    python3 GlobalSweep34.py /tmp/a182510-global-sweep 34 "$triples"

No new remote build, no Lean/stock verdict and no official submission.
