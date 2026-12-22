# MO-131787 enumeration milestone

Original queue #35, distinct from the registered 2k-1 closure-bound check
and earlier fixed-shape generating subset enumeration. The exact unmarked
rooted shape count for precisely k distinct seeds is the cumulative
A108521 count through k minus the cumulative A000081 count through k-1.
Analytic proof gives exponential base near 4.8486129614 with k^(-3/2)
factor, explicit constants and certified enclosure. Limiting seed slack
is geometric with zero slack probability nearly 79.38%. A108521 and the
known rooted Greg counts are credited; no priority claim. Lean strict
15 declarations exit zero; independent Python replay exit zero. Personal
stage only; upstream #294733 covers the narrower official target and
is open. No GitHub writes by this worker.
