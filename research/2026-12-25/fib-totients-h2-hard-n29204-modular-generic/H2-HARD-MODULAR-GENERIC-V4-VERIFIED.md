# Exact modular cofactor certification without a large Fibonacci evaluation

The generic Lean module proves the existing `stripMany` semantics from a small-exponent prime list. Write (D=\prod p_i^{e_i}), (C=F_m/D), and (J=Q\prod p_i). It verifies (D\mid F_m) and proves (C) coprime to (J) by a finite product of individually checked coprime blocks. For a block (k), the quotient-residue identity is
[
  \left\lfloor(F_m\bmod Dk)/D\right\rfloor=(F_m/D)\bmod k.
]
For distinct listed primes, exponent at most the existing strip fuel, and coprime cofactor, inductively stripping exactly (p_i^{e_i}) returns (C). This is an exact lemma about the unchanged gate, not a weakened hypothesis, direct compiler extension, or proof-checker modification.

Lean 4.33.1 `--trust=0 --threads=1` proved the three generic identities plus two toy `F_9=34` checks in 4.040 seconds, peak 2,206,716 KiB, EXIT 0 and no diagnostics. All five audits used only `propext`, `Classical.choice`, and `Quot.sound`. The 290,744-byte artifact has SHA-256 `f069972f51a96b3291d975fbda0f040e83ec1b653a715159fe83be4ebfee01a7`. This is not an actual H2 case, qualifying official proof, or stock check.

For prospective hard n=29,204, a separate exact arithmetic replay checked all 13 coprime factors of (J) with maximum modular operand 261 bits (the unsplit modulus was 1,697 bits; (F_m) is 20,274 bits). This is static evidence only. Baseline V1 stopped at the resource guard after bounds/prime lists; V3's unsplit experiment had a proof diagnostic then a resource guard. The failed V3's intermediate `sorryAx` audit is not valid evidence. The public generic V4 declarations correct that proof explicitly and are verified; solving the entire hard row still requires the exact wheel and final arithmetic checks.
