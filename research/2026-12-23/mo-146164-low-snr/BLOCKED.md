# Boundaries and remaining questions

- Fixed finite dimension only. The proof does not control the constants uniformly as dimension grows or correlations approach modulus one. Exchanging the low-SNR and infinite-Toeplitz limits remains open in this packet.
- Fully parallel covariance handled exactly as a separate scalar reduction. Several distinct parallel classes, heterogeneous gamma shapes, and non-unit pilot rates are outside the theorem as stated.
- Analytic density integration, asymptotic estimates, and Borel transform were paper-checked only. The Lean core is not an official-source target proof. Official canonical fixed-noise theorem was independently merged in #174098 and requires no duplicate PR.
