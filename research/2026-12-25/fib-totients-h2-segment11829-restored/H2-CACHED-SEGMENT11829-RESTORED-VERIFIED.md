# Verified local H2 window 11,829–12,340

The exact ninth window verifies 512 originally requested comparisons, including all five residual rows, with 16 packed route blocks. The local kernel theorem is WiderH2Segment11829.covered. Independent replay passed all 512 route decisions and 1,952 residual wheel probes.

Strict Lean 4.33.1 --trust=0 --threads=1, one CPU, nice 19: EXIT 0 in 77.719 seconds, peak 3,516,400 KiB, no warning or guard, standard axioms only. Exported olean 763,592 bytes, SHA ff9309ecde5f33afed103d8803fc22307abadf33cf9cab082667904328e09456.

7,840 contiguous cases from n=4,501 through n=12,340, plus the original independently proved n=29,204, give 7,841 unique comparisons out of 27,004. Exact local verification only, not official stock, full H2 completion, or an official submission.
