# Original comparison n = 18,151, end-to-end strict Lean

`WiderRankWheel18151V5.comparison` unconditionally proves that the totients of F(18,151) and F(18,152) are unequal. This is one new, disjoint strict local case, not a complete H2 or a stock/official verdict. The earlier generic lemma and the other numerical cases are distinct from this verification.

All candidate large prime ranks at the lower-bound index 18,152 lie in the multiples of 2,269 after discarding verified small-smooth ranks. The two relevant residue progressions modulo 4,538 give exactly 622 distinct wheel survivors below the boundary 3,671,243. Symbolic proof handles progressions' injectivity and disjointness. Thirty-six audited short blocks independently determine the full product and Euler numerator; no block has over 19 surviving terms. Multiplying the candidate product by the boundary already exceeds 2^12,706, which bounds F(18,152). Thus the actual Euler tail dominates this candidate prefix and the exact normalized gap is positive. This avoids enumerating the original residual's larger trial set with the giant Fibonacci cofactor.

Pinned Lean 4.33.1, trust 0 with one CPU: EXIT 0 after 8.1797 seconds, peak 2,424,800 KiB, no diagnostics or guard. All seven expected audits are standard-only (the exact scalar gap is axiom-free). Local compiled object 768,312 B, SHA-256 8980c95d7d9d9cf635d75dc47387e389c298b6a26927df3022bff7577b2efd4f. Earlier stopped or failed versions were diagnostics only and never counted; V5 here has its own exact accepted local audit.

Current local coverage: 12,448 consecutive indices from 4,501 to 16,948 and the two disjoint indices 18,151 and 29,204 = 12,450 of 27,004. Do not double count either when later windows include them.
