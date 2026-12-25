# LeftToSolve Complete Proof Package: `mo-358119`

- **Problem**: `mo-358119` (45 pts, Open on `main`; see submission caution below)
- **Type**: **Complete Proof** (`proofs/mo-358119.lean`)
- **Target**: `type_of% @OMA.S_mo_358119.main`
- **Verification**: Lean `v4.33.1` (`exit=0`, 0 warnings), axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py --code` PASS, Independent Reviewer APPROVED.

## Mathematical Summary
Proves both exact admissible tuple counts formalized in `OMAStatements/S_mo_358119.lean`:
1. **Pigeonhole for primes `q ≥ 5`**: If `S.card < q`, the image of `h ↦ (q - h % q) % q` has size `< q`, leaving a residue `r < q` with `¬ q ∣ r + h` for all `h ∈ S`. Hence for `S.card ≤ 4`, `Adm S` depends only on `q = 2` and `q = 3`.
2. **Parity (`q = 2`)**: `0 ∈ S` forces all elements of `S` to be even.
3. **Modulo 3 (`q = 3`)**: Covering `{0, 1, 2} mod 3` refutes admissibility; conversely avoiding one residue mod 3 certifies admissibility.
4. **Exact counts**:
   - `h = 6`: `{0, 6}`, `{0, 2, 6}`, `{0, 4, 6}` → `card = 3`.
   - `h = 8`: `{0, 8}`, `{0, 2, 8}`, `{0, 6, 8}`, `{0, 2, 6, 8}` → `card = 4`.

## Submission Caution (Live Repo Audit)
- As of 2026-12-25, `proofs/mo-358119.lean` is not merged on `main` (HTTP 404), but there are **8+ open PRs** (`#315452`, `#290443`, `#226617`, etc.) and an explicit formalization-scope mismatch noted in `S_mo_358119.lean` (the MathOverflow question asks for arbitrary last element `h`, while the statement only formalizes `h = 6` and `h = 8`). Verify current open PR status before submitting.

## Official Submission Instructions
1. Fork and clone `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `proofs/mo-358119.lean` into `proofs/`.
3. Verify locally with `./tools/check.sh proofs/mo-358119.lean` and `python3 tools/lint.py proofs/mo-358119.lean`.
4. Open a PR against `main` proving `mo-358119`.
