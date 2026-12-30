# Narrow concrete cubic scalar verification experiment

This is the single reviewed correction to CircleCI run #674, on the same
isolated branch. The original attempt remains at 4e229aea6b367c214d29fe692dc6db2c5bf16f4e
and in run #674's original diagnostics. Neither file names nor theorem
statements changed. The three changes address the exact reported errors;
keep genuine per-file logs regardless of the outcome. Neither
this driver nor a successful run is the official Left to Solve stock check.

* CubicVerifiedRoots.lean: byte-exact previously checked Init module.
* ConcreteRoots.lean: instantiate its t ≥ 750 Cardano/complex roots/one
  common norm identity with pinned Mathlib concrete structures.
* ConcreteTaylor.lean: independent complex exponential Taylor convergence
  and majorant, log disk, exp/log branch, and real Taylor majorant.
* ConcreteLogEndpoint.lean: independent real scalar endpoint experiment.

Formal Conjectures and Mathlib are pinned in run.sh. No extra axioms,
native_decide, retries, modifications of the software pins, or downloads
from authentication-protected sources are required.
