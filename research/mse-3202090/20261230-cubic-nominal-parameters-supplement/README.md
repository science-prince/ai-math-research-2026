# Nominal K/R/S₂/radius construction, exact original replay

This package supplies exact chosen parameters, not new bounds or a new exclusion interval. From standard nonnegative real ceiling sandwiches it constructs the actual K, R, S₂ with the already proved `CeilingPacket` and `Bounds`. From elementary ordinary exp/log rules and explicitly supplied exp bracket inputs, it constructs `r=exp(log(12.9)/160000)` and proves r>1, r^160000=12.9, and the precise upper and lower scaled logarithm inequalities. It also transports the exp brackets to the real logarithm inputs of the existing small-log and terminal scalar modules.

Kernel status: original Lean 4.33.1 exited 0 in 13.395 seconds; 37 nonempty standard-only audits and 3 no-axiom audits, two advisory unused-OrderedRing lint warnings in the plain monotone log endpoint rules. There are five new exports and no further mathematical q or m range. Actual real exp estimates and concrete ceiling implementation are explicit inputs. This is a supplement to the [rounded scalar closure](../20261230-cubic-rounded-scalar-closure-lean/README.md), not an independent mathematical stage. Full stock and complete finite check are not claimed.

Combined stdin SHA-256 `5882a95a4c28b812f9418e8d65ebe6f1534f98b133e41e238e63aff0e72693b2`; source `9b34952f0b5601c3bad3cc6f100aea710e99b8303f640abc67ad7895546b63ea`; raw `4232287db0ed5ab4e3a9a2715ded3960d5e8103ec1149d1af8b7df36cfee6f57`.

```sh
set -o pipefail
python3 replay.py | lean --stdin
```

Credit: science-prince / dot + GPT-6.2 Sol (Max).
