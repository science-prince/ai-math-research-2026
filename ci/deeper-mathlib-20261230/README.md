# Narrow concrete cubic scalar verification experiment

One CircleCI free run, in an isolated CI branch. Sources in this directory
are tests; retain each actual status/log, including any failure. Neither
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
