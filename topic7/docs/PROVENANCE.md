# Provenance and scope

The platform target is StrongSensitivityConjecture.nisanExample_sensitivity from FormalConjectures/Paper/StrongSensitivityConjecture.lean at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 of google-deepmind/formal-conjectures.

The original target assumes a positive natural n divisible by four and concludes sensitivity (nisanExample n) = n / 2 + 2. Those assumptions and the conclusion are all retained.

The Left to Solve baseline is commit 25e39bdc88c3984298db432d67fd5ddf8ce1b597; original proof file proofs/StrongSensitivityConjecture.nisanExample_sensitivity.lean credits niclorusso. The companion file proofs/StrongSensitivityConjecture.nisanExample_blockSensitivity.lean already demonstrates ring normalization followed by norm_cast for the same accepting-layer condition. This submission adapts that local simplification into ni and preserves the rest of the original proof.

The platform submission is commit f9421025b3819410bf2bc0533118143350095cd6, PR https://github.com/lefttosolve2/open-math-agents/pull/81703. Its single-import, type_of% target and full proof are copied byte-for-byte into this directory's proofs/ file.

NisanSensitivity.lean supplies a standalone Mathlib project: it copies only the four needed upstream definitions, removes dependency on FC metadata/linters, and writes the same complete theorem type explicitly. It neither assumes nor copies any unproved upstream theorem. verification/AxiomAudit.lean checks this concrete type and prints all axioms of OMA.solution. The standalone and original-import checks are distinct evidence.

This is an existing-result proof optimization, not a new result about the general sensitivity conjecture. No experimental data, new literature or new mathematical discovery is claimed. See NOTICE and LICENSE.
