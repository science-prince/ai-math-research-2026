## Python verification log
```
verified V=45 E=360 F=239 Counter({3: 238, 6: 1}) genus=39
hexagon (5, 6, 14, 15, 22, 20) labels ((0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 6))
star switches {2: 9, 4: 36}
face-orbits sha256 add2541c78f4071b40c505a0927d2007aadaab2e7ef15f02ac19535806bc1af0
rotation sha256 a6e00d2f4e3ec9a3765af2ad856b1b18454a1ccdd6bf2da3a5177b72bf103704
```
Run Python with assertions enabled. The Lean program is a standalone rotation certificate (not the official `OMA.solution` theorem), and verifies the cyclic neighbor coverage, dart first returns, numerical genus upper/lower arithmetic, and star-switch counts. No topology theorem is assumed as a Lean axiom.

## Actual Lean 4.33.1 kernel replay
Ran `lean --threads=1 --trust=0 --stdin < J10R39.lean`, exit 0. The standalone certificate uses no placeholders, unsafe evaluation, or nonstandard axioms.
```
'J10R39.all_links' does not depend on any axioms
'J10R39.all_darts' depends on axioms: [propext, Quot.sound]
'J10R39.face_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'J10R39.lower_if_euler' depends on axioms: [propext, Quot.sound]
'J10R39.switches' does not depend on any axioms
```

## Code block SHA-256 (UTF-8, final newline)
```
d315302b3538d24115c80dc78bdfa9aba61b91f243bc8ed1273bb44860a81d3d verify.py
1a4995c82a63fe67d1671cf32ed2bd8e0c7227b332a690847843c968c8d60b72 J10R39.lean
```
