# Deeper #12: p=73, n=743 probable-prime candidate (not a certified prime)

## Exact lead and reproducibility
Official current four-exponent target: mse-4756846.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2 (official live TXT read at 21:09 Beijing, parent main blob 05562aba8323eb40f39a1918905ec836032768ee). No exact proof or new registered reduction was on main at that check. This checkpoint is not proof of this leaf or the original conjecture.

N = (F_743^73 + F_744^73)/(F_743 + F_744); 37,105 bits, 11,170 digits.
Canonical lowercase hexadecimal (no prefix/newline) SHA256 e477d9755f9700b4e60bd29d497ee6655a13f5a4e1465d0f72bc5d4c4fa64a51.
Canonical decimal (no newline) SHA256 ea342671504b6737fca8fa5666fb7e064c142472e2e5ed9aeeb3b581318765bf.
- `PeriodScan.py 451 1000 200000000 420 73` reached n=743. It verifies arithmetic exact division, then the base-2 Fermat residue and GMP 6.3.0 `mpz_probab_prime_p(N,24)` return 1 (probable, not certified); CRT independently reconstructs the same N from 72 consecutive Fibonacci moduli at the hit:
THROUGH 740 {73: [141, 92, 57, 0]} {73: 242.782} wall 251.942 prp {}
BASE2_PASS 73 743 37105 1 e477d9755f9700b4e60bd29d497ee6655a13f5a4e1465d0f72bc5d4c4fa64a51
FINAL range 451 743 trial_limit 200000000 counts {73: [141, 94, 57, 1]} hits {73: 743} digest {73: 'f6211b5aba54d2fe01ec44f44908fa31e0d0bf72f650fcab640d793ac4f4c983'} seconds 279.059

- `P73StrongMR.py` repeats the integer construction with Fibonacci fast doubling and a homogeneous Horner polynomial instead of the direct quotient. Independent Python builtin bigint strong Miller–Rabin base 3 passed (v2(N−1)=5, v2(N+1)=1, r=2 at −1), actual log:
STRONG_MR 3 index 2 first_residue_hex_sha 43cae62b1eb239b1ed0d134d08245ba3afb1b670a32824b29000f7fecd512f4a seconds 193.49466
  The invocation continued to base 5 but that extra test was intentionally interrupted; no base-5 result claimed. Running this archived script defaults to the exact original bases 3 and 5. Runtime for base 3 was ~193.5 seconds; compiling or replaying the short Lean files does not run MR.
- `P73Exact.lean` separately kernel-verifies the exact hexadecimal integer, bit length inequalities using shifts, F742·F743·F744 | N−1, and N mod 146 =1:
'ExactFibQuotient733743.exact_literal' does not depend on any axioms
'ExactFibQuotient733743.exact_bits' does not depend on any axioms
'ExactFibQuotient733743.special_divisor' depends on axioms: [propext]
'ExactFibQuotient733743.cyclotomic_residue' does not depend on any axioms
EXIT 0 SECONDS 7.726284 BYTES 10192 SHA256 1d19cfcb42c624f72e5686be62ddbe12962b970486032fbe0e67f5277c12e1e6

## Certified factorizations or explicit divisor blocks, not complete factorizations
`P73Factors.py` is exact trial division through 2,000,000 on N±1 and verifies D=F742·F743·F744 is a divisor of N−1, not that D is fully factored. Actual output:
N+sign -1 trial_factors [(2, 5), (3, 2), (7, 1), (13, 1), (19, 1), (23, 1), (29, 1), (37, 1), (73, 1), (557, 1), (743, 1), (953, 1), (1489, 1), (2417, 1), (6679, 1), (9181, 1), (63799, 1), (207017, 1), (467729, 1)] fully small prime powers bits 169 remaining bits 36937 with structural divisor bits 1573 remaining bits 35533
fully_factored_cube_too_small True even_all_structural_cube_too_small True
N+sign 1 trial_factors [(2, 1), (31, 1), (41, 2)] fully small prime powers bits 17 remaining bits 37089 with structural divisor bits 17 remaining bits 37089
fully_factored_cube_too_small True even_all_structural_cube_too_small True
The known N−1 structural-plus-trial divisor is 1573 bits (~4.2% of N), while the provably fully factored small component is 169 bits. N+1 fully known part is only 17 bits. Even allowing all the structural divisor as known factorization, this does not meet the ordinary Pocklington sqrt bound or the usual smaller BLS/Lucas sufficient bounds. Factoring or certifying the remaining ~10,700-digit cofactor is not a practical substitute. The exact 3012-digit earlier p67 witness used PARI/GP 2.17.2 `primecert`, 290 Atkin–Morain links plus a terminal Pratt certificate verified in Lean; consult its credited verifier/source https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-4756846.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.lean . GP/PARI, Sage, Primo/fastECPP were not installed or cached on the authorized local machine. No service was enrolled, installed, paid for, or invoked with N. Best cert route is a legitimate ECPP generator with demonstrated large-instance capacity followed by locally independent certificate verification and official Lean kernel verification. Current candidate remains PRP.

## Narrowing reduction draft (no submission)
Exact proposed official diff path `reductions/mse-4756846.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.lean`. H1 explicitly poses primality of the one N above; H2 retains all witnesses for p=53,107,113. The main implication is a pure list case split plus witness 743. This is a genuinely narrower explicitly open computation, not a proof of prime or a completed problem. Credit the earlier same-form p67 reduction by @bigdegenenergy and this new candidate by @science-prince. Draft source is `P73ReductionDraft.lean`, 1347 bytes, SHA256 ed0f0d36ac984bd6576deb78095bde894cdcecece0027a2f739666e6702e05ba.
- Actual current official repo tools/lint.py Git blob 0b4b429aaa70dccf629d6c7b668659c8b2b2b995 in --code mode, checked draft over stdin: EXIT 0; {"ok": true, "checked": ["/dev/stdin"], "errors": []}.
- `P73SplitReplay.lean` is generic exact logical replay of the case split, Lean 4.33.1 strict:
'Fib73SplitReplay.split' depends on axioms: [propext, Quot.sound]
Replay EXIT 0 seconds 1.513491 SHA256 67b66aa9b9a0b5d4f9249a1f70fb7d56dba6092ea32bd3348da233a07d55d7d3 Draft bytes 1347 SHA256 ed0f0d36ac984bd6576deb78095bde894cdcecece0027a2f739666e6702e05ba
- Full catalogue lint plus pinned official parent and Mathlib stock check are NOT done. Exact module provides no local compiled Mathlib cache. Before stock check/submission, refresh exact path and open PR competition, and only publish a reduction after strict unmodified check succeeds. Prefer exact authorized cached environment, do not retest a currently rate-limited remote fetch.

## Other finite scanning
p53 n=451…1040, precisely 590 newly verified composites, old 2…450 unchanged. See Checkpoint.md and Scan-1040.md. n≥1041 is necessary for a prime.
p73 n=2…742 all computationally certified composite by divisor or failed Fermat test; 743 only PRP.
p107,113 n=2…547 all computationally certified composite; first 2…450 counts in Scan-1040.md, independent completion of second sweep:
FINAL range 451 547 trial_limit 200000000 counts {107: [37, 33, 27, 0], 113: [51, 22, 24, 0]} hits {} digest {107: '913f5b4e9789f16cecf130ac55bebc43019f889bab1801e3f4a39208e18a7068', 113: 'd84373c40890a3d478144e3c0e7d62f6d60d2acfa9762b72bab198f77f7ab63a'} seconds 445.124
No open command is left running. No official PR written for #12.
