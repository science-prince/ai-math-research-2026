# Hardest original residual n=29,204: baseline gate isolation

The unchanged V75 finite proof gate architecture was tested on the exact original row at n=29,204 (cutoff 1,793,133; surviving ranks 49 and 149). The bounded check reached the **bounds and prime-list gates**, both with no axioms, first observed together at t=10.077 seconds. It then reached the aggregate 4.25 GiB RSS guard after 28.157 seconds (sample 4,462,684 KiB; minimum system availability 6,858,412 KiB). No small-coprime gate, wheel, gap or final theorem was observed, no compiled artifact, and no rejection or new case.

Independent exact arithmetic confirmed all prerequisites, including 48,602 exact positive AP window cells and 20,982 admissible wheel cells. That replay is not a proof-checker verdict. This baseline motivates replacing the short-prime coprimality evaluation by an exact modular cofactor certificate; it does not prove the wheel will fit.
