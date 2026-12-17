# Left to Solve #54: spatial survivor fluctuations and Gaussian forecasting

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Wider with independent root replay.

The fixed-time centered spatial profile has a Brownian-bridge component independent of the total. In the space-time limiting Gaussian field the halfway lower-half survivor count improves terminal total forecast MSE from 7/24 to 1/6 relative to the full prior totals alone. This is not a finite-run percentage guarantee. Proofs of probability, interpolation and limits are on paper. Eight strict Lean 4.33.1 Init modules, kernel and 46 named audits cover deterministic deletion transport, total ordering, and the covariance/forecast arithmetic; independent root histories and rational checks match.

Outer SHA-256: `caca5365cf37173cf79125bbbbadc7ee23297d54ec383e99c4b836571a465870`. Inner SHA-256: `f355969d91c7d5ad0d34e1977724dde2f54dfe2797a651dab480df3f93fde878`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
