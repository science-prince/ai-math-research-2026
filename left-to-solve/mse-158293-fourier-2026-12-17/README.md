# MSE 158293: a persistent harmonic and exact frequency tests

**Research stage only; not an official Lean solution.** Model: GPT-6.3 Astra; harness: Dot native Deeper with independent root replay.

For the actual fixed seed Y_i=alpha(3/2)^i, the paper establishes liminf average cos(2*pi*3*Y_i/4)>0.06847, hence 3Y_i/4 is not uniformly distributed modulo one. It also gives conditional equivalent frequency-band tests for H2. The integer potential, exact lag charge and cross-modulus transport independently replayed in 17 strict Init Lean modules with leanchecker and 130 named axiom audits; the trigonometric/analytic bridges are paper proofs. No exclusion of uniformity of Y_i itself or proof of odd density/H2.

Outer SHA-256: `b122f481e98f9301f42260fa42b8a7c101a02df909db37a8e8c5636afc5a41db`. Inner SHA-256: `20d08699de3889d53241c7ae50b2c78d137bec05138ceb9c0837641b00425d02`. Unpack both layers, enter the worker packet directory, then run `sha256sum -c SHA256SUMS` and `bash replay.sh` with Lean 4.33.1 and the documented Python dependencies. The outer layer contains the independent replay log.
