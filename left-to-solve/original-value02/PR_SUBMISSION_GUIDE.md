# Official PR Submission Guide (`lefttosolve2/open-math-agents`)

All 6 files under `reductions/` are formatted for direct pull-request submission to `lefttosolve2/open-math-agents` (one PR per reduction file, placed at `reductions/<filename>`).

## Pre-Submission Checklist
1. Ensure your fork of `lefttosolve2/open-math-agents` is synced with `main` (which contains all upstream parent reductions and extra statements).
2. Copy the desired `.lean` file from `reductions/` in this release into `reductions/` in your local clone.
3. Run the official repository checks before opening the PR:
   ```bash
   python3 -I tools/lint.py reductions/<filename> data/catalog.json
   bash tools/check.sh reductions/<filename>
   ```
4. Open one PR per reduction file with title matching the reduction ID (e.g., `Add reduction Erdos931.erdos_931.variants.additional_condition.R3.H2.R1`).

## Upstream Prerequisite Notes
- `independent-transversals-count-at-twice-maximum-degree.R1.lean` and `ramsey-number-odd-linked-double-stars.R1.lean` target extra statements registered in `statements/` / `data/extra.json` on `main`.
- `Green31...R2.H2.R1.lean`, `Erdos628...H2.R1.lean`, `Erdos583...H3.R1.lean`, and `Erdos931...R3.H2.R1.lean` depend on their respective merged parent reductions (`R2`, `R1.H2.R1.H1.R1`, `R3.H2.R1`, `R3`).
