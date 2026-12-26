# Official Submission Guide for `opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1`

1. **Repository**: https://github.com/lefttosolve2/open-math-agents
2. **Target file path in PR**:
   `reductions/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1.lean`
3. **Prerequisites on `main`**:
   - `statements/opg-quartic-rationally-derived-polynomials.lean` (already merged on `main`)
   - `reductions/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.lean` (already merged on `main`)
4. **Local verification commands** (from repo root):
   ```bash
   python3 -I tools/lint.py reductions/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1.lean data/catalog.json
   tools/oma.sh check reductions/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1.lean
   ```
5. **PR Checklist**:
   - Place ONLY `reductions/opg-quartic-rationally-derived-polynomials.R1.H2.R1.H1.R1.H2.R1.lean` in the pull request (do not commit the `.md` or `.txt` files from this archive).
   - Verify `tools/lint.py` returns `"ok": true` and `OMA guard: ok` with axioms `[propext, Classical.choice, Quot.sound]`.
