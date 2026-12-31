# OEIS A182510 — exact boundary inverse, bit-parallel sieve, and polynomial parity folding

**Partial research, through December 31.** Exact signed-integer reductions of the three open R3.H2.R1 phase hypotheses. Does not exclude every actual boundary, prove exactly eight zeros, or claim a Mathlib/official stock verdict. dot + GPT-6.2 Sol (max), Wider, 2026-12-30.

## 2026-12-31: higher-order work, still partial

- [Binary-run lift and exact Mersenne root](RunLift.md): proof of the affine XOR criterion with signed masks and the resulting higher precision for both multiple-of-six roots. Mask \(N=2^t-1\), \(t\ge3\), gives a complete three-value formula for the +36 local inverse; it does not evaluate the true boundary registers. Two independent algebra audits.
- [Two-engine boundary gate](BoundaryGate32.md): 95 actual register pairs with five offsets, 570 direct probes, shared SHA256 `f0ed1930828e2fca29b3b14ff5f587834f043cea1067e4498e19b8bca8b84e00`. New infinite residue exclusions at \(k=26,28,29,30\); \(k=27\) is a baseline repeat. In particular for \(k=26\), only the −2 offset at \(u\equiv25\pmod{32}\) remains.
- [Literal sweep and 34-bit seed](GlobalSweep34.md): one direct 128-bit run certifies the known eight zeros through \(25{,}769{,}803{,}775\). The complete width-34 modular set has 354 classes; the three restricted leaves retain 50, 34, and 40, so no leaf is solved.
- [Parity-tree density bound](ParityTree.md): branching count using the already validated phase shifts. All actual zeros have upper density at most \(1342187554/(3\cdot2^{274})\) with the new seed, about \(1.474\cdot10^{-74}\). The older doubly checked seed alone proves a bound below \(7.075\cdot10^{-74}\). Neither statement proves density zero or finiteness.

- [Sparse jump reduction](SparseJump.md): the −2, −13 and +36 hypotheses reduce to one signed integer jump whose exact image has one element per binary run of the odd normalized mask, including its leading zero run. The three comparison registers must have magnitude at most \(2B\) and exact valuation \(k+1\), rather than merely matching a congruence. Reference strands and actual versus synthetic audit sizes are explicit.
- [Adaptive obstruction and block signatures](AdaptiveTransfer.md): exact registered-leaf obstruction to any fixed absolute dyadic modulus; the compactness equivalence for adaptive whole-layer rejection; general fixed-word higher-digit carry signatures and small exact modulo-4 transfer. The constructive signature recurrence is not claimed polynomial in the scale.
- [Constant-target layers and signed quotient transfer](ConstantTargets.md): 407 exact valuation-offset comparisons become a single positive constant target for every odd multiplier (not 407 exclusions); explicit joint-zero conditions and an exact integer overflow-cocycle route for attacking the comparisons.
- [Live alternate branch and 24 score sites](ScoreSites.md): two independent calculations of R3.H2.R2.H1 for k=15..22, all pass; scope note distinguishes the R1 source hypotheses from the displayed R2 live steps. Not a proof or disproof.

## What was proved

For arbitrary true boundary B=3Mu, M a power of two ≥128, define N=B/M, X=a(B)/M, Y=(a(B+1)−1)/M. The verified dyadic congruence and signed XOR splitting give a unified exact, reversible quotient recurrence across offsets −13 to +36, using the known small bilateral reference orbit. The half of the recurrence with negative offsets uses mask N−1, positive offsets mask N; both allow arbitrary negative integers.

- Phase 0 offsets −12, 0, +36: zero is exactly X=ρ_j(N,Y), where ρ is the unique INTEGER root of an explicit fixed-point calculation in at most log₂L+1 iterations (L smallest power of two > N). Bounds and uniqueness are mathematical; no actual target excluded solely by the algorithm.
- Sharper when choosing M maximal (N odd): ρ_−12 has a direct single-valuation closed form. For even Y it is zero; for odd Y, p=(N−1)/2, y=(Y−1)/2, T=(N xor p)−y. If T=0, root=2N; otherwise r=v₂(|T|), q=p mod2^r, b=bit_r(p), root=2(1+2q−b·2^(r+1)). In particular its absolute value ≤2N and it is 2 mod4. Separately ρ_36≡4 mod8 for every odd N, verified by exact finite congruence calculation; this yields adaptive necessary 2-adic valuations of a(B).
- Phase 1 offset −2: zero iff Y=0 exactly.
- Phase 2 offset −13: zero iff X=Y xor N exactly.

All exact official residue/range restrictions are retained. See [BoundaryBridge.md](BoundaryBridge.md) for statement, signed bit proof, two-sided fixed-point contraction, closed form, precise phase-offset translation and upstream attribution. The prior R2 force_gain, R2.H2.R1 four-iterate inverse and R3 short-return work are acknowledged; these are not claimed as new.

## Real verification

[BoundaryBridge.py](BoundaryBridge.py) (arbitrary signed Python integers) and [BoundaryBridge.js](BoundaryBridge.js) (independent BigInt sign-normalized quotient) run independently, both EXIT0. [BoundaryBridge.log](BoundaryBridge.log) preserves actual stdout and terminal exits.

- 25,668 synthetic translated-state checks including deliberate boundary roots, negative values, and wider signed integer cases. Both compare physical local recurrence, quotient, direct fixed point, contraction, closed form, adaptive parity and phase equality. Shared digest `8a6a9cdade063ffbf5d06bd6ff6dc86cbdd24acf1c4c842805e95050a07a5ea0`.
- Complete 256-states mod8 enumeration: 32 (mask,Y) cases, unique X residue 4. Shared digest `34fb422c0de1a6e5baf947bb27a83f0d910d63cd631fdeed0ac95f1b33e1087e`. Root independently replayed all 256 BigInt cases and checked the official residue translation.
- Full genuine signed recurrence through at least 3·2^22: all 53 relevant R3 candidates beyond 3145728 (23/12/18 per phase) have identical actual records, no new zero; shared digest `b7a0b4ba9de2a95948e65ee43c6af222566776c7c75db63ab46ab0dc2de87c12`. This is finite evidence, not a proof of the universal target.

Run:
```sh
python BoundaryBridge.py
node -e "$(cat BoundaryBridge.js)"
```

## Credits

Original sequence [A182510](https://oeis.org/A182510), Alex Ratushnyak. Original statement [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f/FormalConjectures/OEIS/182510.lean). Existing official R1 @marcusbuffett, R2 @MrSeizy, R2.H1.R1 @parton69, R2.H2.R1 @a458312, R3 @Interne52105110, R3.H2.R1 @billylubanski with credited earlier contributions. [Exact parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA182510.conjecture1.R3.H2.R1.lean). Independent derivation of the current narrowed scope; no absolute priority or official completion asserted.

## Second stage: exact period-aware bit-parallel algorithm

[BitParallel.md](BitParallel.md) proves the signed binary subtractor/borrow recurrence, packed XOR-prefix inversion and period-aware doubling, finite-width safety, and exact optional early stopping after the known zeros are isolated. This provides a precise computational certificate; not a solution of the universal zero conjecture. Prior official period and gain work remains attributed.

- [BitParallel.py](BitParallel.py), [BitParallel.js](BitParallel.js): two exact independent implementations, both audited every bit/borrow/zero column through n=10000 (16 planes), identical trace SHA 2e54734b…; Root independently audited 20 planes through 20000, every comparison matched.
- [BitParallelRaw.py](BitParallelRaw.py), [LiteralLarge.js](LiteralLarge.js): full-width and literal signed BigInt cross-checks. Actual full range **0 through 268,435,456 (2^28)** shows exactly the eight known zeros (finite statement). Raw full-width 56-bit certificate 137.51s, period-aware exact early stop 34 bits 27.86s, independent literal signed direct iteration 14.187s. At 2M inputs Python packed is faster than Python literal, but JS literal is faster than JS packed; no universal speedup claim.
- [GlobalSieve.py](GlobalSieve.py), [GlobalSieve.js](GlobalSieve.js): exact complete period at mod 2^26, 201,326,592 residues checked; 166 zero classes, identical SHA `ac3ecb1740e5eece84978b16b3bc07f1966c6a5ffec18f56de08a4bcb28ff093`. Intersecting existing three R3 phase lists gives 22/10/24 residue classes; applies to any index by modular periodicity, but does NOT exclude every candidate. This is an application of the algorithm, not an additional separately counted finite-sieve result.
- [BitParallel.log](BitParallel.log): complete raw commands, stdout, and actual EXIT0 for every reported run.

No Lean kernel or official checker has been run for these mathematical scopes. The universal exact original statement remains unresolved.

## Third stage: polynomial parity-folding and 109 infinite valuation strata

[ParityFold.md](ParityFold.md) gives the exact linear half-period borrow-difference identity, the weighted adjoint folding recurrence with all initial/terminal corrections, and a polynomial-complexity improvement in §§8–9. The official half-shift/periodicity theorem is used with attribution. The new invariant is Δ^(d+1)w=0 after d folds, where Δ=1+σ³; hence all folded weights have period O(d+1), permitting exact half-word compression. The algorithm stops before a non-periodic wrap could occur (2Q>P); the complete direct carry word then has length O(k+1). This is a proved polynomial algorithm in k, not a claimed proof of the global zero conjecture.

- [ParityFold.py](ParityFold.py), [ParityFold.js](ParityFold.js), [ParityFold.log](ParityFold.log): initial half-scale variant; genuine EXIT0 in both implementations and identical 49 triples through k48 (SHA256 650a32dadd05aadd01755ce92e4cbb29b17802f3f24fc0e4d64c48d3ab696af9). Direct literal BigInt cross-check through k24.
- [ParityPoly.py](ParityPoly.py), [ParityPoly.js](ParityPoly.js), [ParityPoly.log](ParityPoly.log): final exact compressed variant, independent reversal/forward-backward adjoints. Both actual EXIT0, complete 513 triples through k512 identical (SHA256 `950f267690d4a55a05e2191587689432cfc5e3f65c518aed2f5eaabf3b410b65`), first 49 triples agree with earlier version. Actual max direct base level 10 (3072 bits), max stored compressed weight period 1536; Python 4.685s, JavaScript 16.552s including direct literal audit through k24. No gigantic array of length 3·2^512 is created.
- [ParityPolyUnsafe.js](ParityPolyUnsafe.js), [ParityPolyUnsafe.log](ParityPolyUnsafe.log): the discarded initial Number implementation and its actual diagnostic disagreement above 2^53. It is not a valid computation and does not support the verified result. The corrected implementation uses exact BigInt quotient/remainder parity and giant interval endpoints.
- Independent Root audit: third exact BigInt compressed implementation through k128, all 129 triples matched; max direct floor 8 and compressed word 384. Root also checked all 513 recorded triples in the two successful logs, the first 49 from the half-scale variant, and the high histogram.

For B=3·2^k u, u odd and positive, k≥21, the actual boundary parity triple determines which of the three registered residual phase groups cannot contain a zero. At every permissible valuation at least one phase group is excluded. Among k21..512 the four possible bitmask triples have exact frequencies 131 (phase 0 only), 138 (phase 1 only), 114 (phase 2 only), 109 (all three). **The 109 all-one triples exclude all five residual offsets for EVERY positive odd u**, a finite union of 109 infinite valuation strata. The remaining valuation strata are not all excluded, and no universal proof, Lean validation, or official acceptance is claimed. This third stage includes the weaker folded algorithm and its polynomial refinement as one contribution.

Reproduce:
```sh
python ParityFold.py 48
node -e "$(cat ParityFold.js)" 48
python ParityPoly.py 512
node -e "$(cat ParityPoly.js)" 512
```
