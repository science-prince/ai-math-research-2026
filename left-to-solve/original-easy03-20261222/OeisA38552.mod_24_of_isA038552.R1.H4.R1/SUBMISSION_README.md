# Official Submission Guide (`lefttosolve2/open-math-agents`)

- **Problem ID**: `OeisA38552.mod_24_of_isA038552.R1.H4`
- **Contribution Type**: Reduction (`R1`)
- **Repository Path**: `reductions/OeisA38552.mod_24_of_isA038552.R1.H4.R1.lean`
- **Target Theorem**: `OMA.R_OeisA38552_mod_24_of_isA038552_R1_H4_R1.main : H1 → H2 → H3 → H4 → OMA.R_OeisA38552_mod_24_of_isA038552_R1.H4`

## How to Submit to `lefttosolve2/open-math-agents`
1. Copy `reductions/OeisA38552.mod_24_of_isA038552.R1.H4.R1.lean` into `reductions/` of your local clone of `https://github.com/lefttosolve2/open-math-agents`.
2. Run the official verification script:
   ```bash
   ./tools/check.sh reductions/OeisA38552.mod_24_of_isA038552.R1.H4.R1.lean
   ```
3. Open a PR on GitHub with title:
   `Reduce OeisA38552.mod_24_of_isA038552.R1.H4`
   and include the summary from `MATH_DERIVATION.md` in the PR description.
