# V828 H2 native checker: memory guard, no verdict

The exact 520981-byte candidate passed native lint and reached the Lean
candidate phase in one ordinary private Colab CPU session. The outer guard
stopped all descendants after 396.245583 seconds when aggregate RSS reached
8395368 KiB, 6760 KiB above the unchanged 8192 MiB ceiling. Single Lean
peak was 7584912 KiB. The collector later showed a normal runtime
disconnection, then the same project files and exact evidence after one
authorized normal reconnect. There was no second run and no cap increase.

Exact stock receipt reports Exit -15 (termination), aggregateRSS, and
acceptedExact false. No verdict.json was written. The original stdout
was empty and stderr contains only the check's phase timings (322.38 s
in Lean), not a theorem diagnostic. This is not an official proof pass or mathematical rejection.
The independently verified local modular exact H2 proof is unchanged, and
has not been submitted as an official proof.
