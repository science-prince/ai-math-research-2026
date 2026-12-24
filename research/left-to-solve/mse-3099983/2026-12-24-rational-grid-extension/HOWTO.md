# Reproduction

Run `python3 -B complete-base.py 128 12 4000` for the original bounded closure, `python3 -B complete-restricted.py 1024 8 320 targeted` for the 17 original-family cores, and `python3 -B signs4.py` for the sign systems. Python code uses only the standard library. For exact replay use the rounded runtime-independent per-round digests and exact counts; logged wall times naturally vary. No positive solve was found; this is a personal-stage package, not an official Lean proof of H1.
