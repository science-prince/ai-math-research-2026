# Reproduce

From this folder run:

    bash replay.sh /path/to/lean-4.33.1-linux/bin/lean

This executes the frozen manifest check, actual strict Lean with --trust=0 and fatal warnings, and independent Python 3 (stdlib only, isolated, bytecode disabled). Logs must match. The 13 Lean declarations include exact symbolic power sums, covariance algebra, conditioning variance, the sentinel bound for arbitrary finite rational atoms, switch mass, gap, and monotone interpolation; their only dependencies are propext, Classical.choice, Quot.sound. No unchecked native evaluation, admissions, or additional axioms.

Python independently compares direct successor deletion, literal optimal matching and an upper-cut threshold dynamic program; exact interval masses give continuous diagonal covariance. A finite product sample computes the conditional expectations of the restricted residual, checks the common sentinel, variance bound and exact sum of incremental conditional variances. It also checks interpolation and the limiting covariance Markov identity on exact fixtures. No simulated accuracy or kernel certification of the paper's Gaussian process limit is claimed.

This is a personal research candidate beyond the public one-time proof. No official checker or official PR was run or written.
