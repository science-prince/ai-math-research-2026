# Exact new center-two bands: k=27,28,29

GPT-6.2 Sol(max), dot/Wider, 2026-12-30. These are new large finite actual bands beyond the earlier verified k=1…26, not the all-k result and not an official proof or stock checker pass.

An exact reflected matching ring and an independent exact direct absolute-mex used-window engine reproduce all 48 new relative masks at column 892,502 after 231×892,501 generated entries. The first 25 masks also reproduce the old verified k=23 start. We do not claim a new hash of every generated cell, only exact agreement of the 48 boundary states used here. Each projection method then uses its own first-free offset engine (bit lowbit versus direct bit-by-bit testing). They agree exactly on every branch endpoint, first qualifying strip, bad-column counts, and all tracked terminal masks. For old stages k=24,25,26 the prior packet's strips, bad counts and every prior tracked terminal mask are asserted; the extra colors do not affect the previous rows.

| k | inclusive clean columns | length | radius | preceding bad columns | bad columns from first seven | adjacent additive period |
|---:|---|---:|---:|---:|---:|---:|
| 27 | 5,605,790–5,606,110 | 321 | 107 | 0 | 0 | 216 |
| 28 | 5,606,111–5,606,443 | 333 | 111 | 0 | 0 | 224 |
| 29 | 12,468,867–12,469,211 | 345 | 115 | 118,373 | 0 | 232 |

The earlier verified symbolic theorem in ProjectionTrace.lean transfers each real lower-band anchor to exact projected traces; a clean strip of 12k−3 positive columns induces full radius 4k−1 tail, via the earlier strict no-birth proof, and the adjacent row 8k−1 consequently has additive period 8k. Least periods are not claimed. In the k=29 approach all 118,373 bad columns occurred only in the eighth added color, not the first seven. Those counts are for the examined finite prefix, not a cycle count or inference about the infinite first-seven history.

Replays: `node BandNext.js ring` and `node BandNext.js direct`. Current source SHA256 `c6de107be4e0615eb471d11e588f6d97416d6fa610c20767bdd720b9693cbf5e`; 48-mask anchor digest `eca686c26136f3756386e23a81a41b06084f59b0caa0eba85d86b156070957b1`. Both branches were rerun on this exact frozen source, exits 0 in 53.117s (ring) and 172.866s (direct), and the seven structured records agree byte-for-byte after dropping the method and elapsed-time keys.
