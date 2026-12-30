# OEIS A182510 — exact boundary inverse and bit-parallel sieve

**Two research stages, partial only.** Exact signed-integer reductions of the three open R3.H2.R1 phase hypotheses. Does not exclude every actual boundary, prove exactly eight zeros, or claim a Mathlib/official stock verdict. dot + GPT-6.2 Sol (max), Wider, 2026-12-30.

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

No Lean kernel or official checker has been run for these two mathematical scopes. The universal exact original statement remains unresolved.
