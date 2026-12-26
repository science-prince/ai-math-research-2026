# Official Submission Guide for `opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1`

1. **Repository**: https://github.com/lefttosolve2/open-math-agents
2. **Target file path in PR**:
   `reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1.lean`
3. **Prerequisites on `main`**:
   - `statements/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.lean` (already merged on `main`)
   - `reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.lean` (already merged on `main`)
4. **Local verification commands** (from repo root):
   ```bash
   python3 -I tools/lint.py reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1.lean data/catalog.json
   tools/oma.sh check reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1.lean
   ```
5. **PR Checklist**:
   - Place ONLY `reductions/opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R2.H1.R1.lean` in the pull request (do not commit the `.md` or `.txt` files from this archive).
   - Verify `tools/lint.py` returns `"ok": true` and `OMA guard: ok` with axioms `[propext, Classical.choice, Quot.sound]`.
