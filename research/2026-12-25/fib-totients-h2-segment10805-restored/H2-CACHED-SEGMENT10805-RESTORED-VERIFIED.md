# Verified local H2 window 10,805–11,316

The exact seventh post-recovery window verifies 512 originally requested comparisons, with all six residual rows and all 16 packed route blocks covered by the kernel theorem WiderH2Segment10805.covered. We used the exact byte-reproduced core, the frozen source catalog and the already verified interval ledger. The independent arithmetic replay recorded six residual rows, 3,978 admitted wheel probes, all 512 route decisions and the original source digest.

Strict Lean 4.33.1 --trust=0 --threads=1, one pinned CPU, nice 19: EXIT 0 in 64.015 seconds, maximum 3,741,620 KiB RSS, no diagnostics or guard; only propext, Classical.choice and Quot.sound. Physical artifact WiderH2Segment10805.olean is 849,936 bytes with SHA-256 578761b5b2d9036668bd42e24eb564ed2bc0b0c00f8627753723cbcae9bbec92.

The contiguous verified range is now n=4,501…11,316, 6,816 cases. An additional independent exact theorem at n=29,204 brings the unique count to 6,817 of 27,004. This is strict local verification only, not official stock checking, a submission, or a full H2 proof.
