# Exact sixteenth H2 window verified locally

Strict Lean 4.33.1 proves `WiderH2Segment15413.covered`, which supplies 512 original comparisons for n = 15,413…15,924. The original packed source is unchanged. An independent exact arithmetic replay verifies the 16 words, eight residual cases, and 4,873 coprimality probes.

On one CPU at trust 0, EXIT 0 took 90.255 seconds; peak RSS was 3,817,048 KiB, with no diagnostics or guard. The audited theorem uses only propext, Classical.choice and Quot.sound. The compiled .olean is 855,744 B, SHA-256 `759f93ac7d4f2a7bb2a1630535f0b0c98e6e88fbb437be5f47e98426fb70ee74`.

The portfolio contains 11,424 strict local contiguous cases n = 4,501…15,924 plus the separate n = 29,204: 11,425 unique comparisons of 27,004. This adds 512 without double-counting. Neither this window nor the arithmetic replay is an official H2 verdict or a complete H2 proof.
