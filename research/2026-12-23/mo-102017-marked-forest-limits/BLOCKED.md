# Scope and remaining limitations

The exact universal-inversion statement is already refuted and merged at official #178350. No duplicate upstream artifact is eligible. The original engineering question asks for fast computation on very large sparse matrices; the present paper provides a positive normal form, limit classification and relative-error bound, not runtime benchmarks, a new million-state solver, or unconditional stability under support changes.

The face theorem analyzes a given finite positive monomial parameter family as all parameters vanish. It does not assume analytic dependence, but arbitrary coefficient oscillations must either satisfy the stated relative limit or be encoded as separate parameter paths. It does not disambiguate a singular unperturbed inverse by fiat. Lean checks supporting rational algebra only; the directed-forest proof, closure proof and real asymptotics are on paper.
