# Matched V11 all-phase controls and exact stock drafts

**Local typed verification over bounded initial intervals only, not the complete H2 or a stock acceptance.** Both V11 methods keep the fixed finite arithmetic statement of `mse-3202090.R1.H2.R3.H1.R1.H2` and use one proof file, with exact no-solution coverage proved through the old bounded exceptions and the new shared wheel. In the hybrid, the wheel rules out small-factor cases and a proved coverage test checks any other unsupplied surviving lane against the full trial product. The supplied list is not assumed exhaustive.

| Variant | First 65,536 lanes, all 120 phases | First 262,144 lanes, all 120 phases | Peak RSS on 262,144 |
| --- | ---: | ---: | ---: |
| V10 phase memo baseline | 22.833 s | 83.449 s | 6,678,196 KiB |
| V11 shared weak wheel, direct keys | 16.816 s | 42.908 s | 5,289,868 KiB |
| V11 shared weak wheel, hybrid supplied keys | 17.653 s | **29.181 s** | **4,889,704 KiB** |
| V11 full wheel, supplied keys | 20.380 s | not run | not run |

Every listed time is from an actual local Lean EXIT0 for the typed scoped theorem; only the standard `propext`, `Classical.choice`, and `Quot.sound` dependencies were reported. Each 262,144 proof checks the same exact 1,798 candidate rows and 120 packets. The direct wheel beat hybrid on the smaller scope but not the larger one. These results are not extrapolated into a full-grid acceptance. The exact same two-window native thread control (47.169 s with one vs 48.179 s with two) did not support relying on parallel speedup; whole-residue versus half-residue atlas checks on 32 fixed moduli passed at 34.156 s vs 24.214 s. Raw evidence is included.

The following exact candidates passed only the unchanged original **lint-only** gate against the 1,894,400-byte cap. No original full stock acceptance is present in this snapshot.

- V11 hybrid (selected for the next whole check), **1,798,392 bytes**, Lean SHA-256 `02ae604f58e9dd94b07f71964e44374a97a707523b24327dba8d6d56dd78e919`; XZ SHA-256 `6817ac2bac5196e0e103999fc7fd73e0e20ff05e1b83fe47da69df34d3eb0afb`.
- V11 direct wheel, **1,508,951 bytes**, Lean SHA-256 `ab72e8776b134d0059b0bdf1c79e24f4a14c3ff87586fcc057d7a6a81e475d74`; XZ SHA-256 `5f2f0f95a86ef5a4ec882535719f143416533038dc5601f12208630579aa0661`.

Reproduction bundle `lean-matched-controls.tar.gz` SHA-256 `8173aa788c34052098815ecae3d55edfe8cce2830f3c23d4cbfaf60f3570b33b`. All numerical data, scopes and proof sources are distinct from the unchanged checker and its genuine 1,800-second Lean limit.
