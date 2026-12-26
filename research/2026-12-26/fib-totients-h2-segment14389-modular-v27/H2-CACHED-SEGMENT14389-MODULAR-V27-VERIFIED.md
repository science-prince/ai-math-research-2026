# Exact fourteenth H2 window and accounting

Strict local Lean 4.33.1 verified all 512 original comparisons n = 14,389…14,900. The independent exact integer replay checks all 16 packed words, all five original residuals and 5,619 coprimality probes. The old hardest residual n = 14,791 is handled via the already audited V26 typed theorem; the other four residual rows and the packed inputs are unchanged.

Single CPU; trust 0. EXIT 0, no diagnostics and no guard stop in 67.587 s; peak RSS was 3,651,440 KiB. `WiderH2Segment14389ModularV27.covered` uses only propext, Classical.choice and Quot.sound. Compiled .olean 768,320 B, SHA-256 `7bd2528515171ef7a7d9a2e7a408c453a3d8192a216b5ac781ab1e6076719367`.

There are now 10,400 consecutive verified comparison indices n = 4,501…14,900 and one disjoint n = 29,204, giving 10,401 distinct cases of 27,004. The change is 512 contiguous and 511 unique from the immediately preceding state, avoiding double-count of n = 14,791. This is not a complete H2 proof or an official checker result.
