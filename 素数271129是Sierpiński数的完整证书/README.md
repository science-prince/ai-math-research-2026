# 素数271129是Sierpiński数的完整证书

# A complete certificate that prime 271129 is a Sierpinski number

本目录提交一个独立、可复用的有限覆盖证书，精确证明：

```lean
Nat.IsSierpinskiNumber 271129 ∧ Nat.Prime 271129
```

本稿只证明 271129 是 Sierpiński 数且 271129 是素数；不证明 271129 是最小的素数 Sierpiński 数，也不宣称解决父命题 `SierpinskiNumber.prime_sierpinski_problem` 的 `IsLeast` 猜想。

This submission proves only that 271129 is a Sierpiński number and that 271129 is prime. It does not prove minimality and does not claim to solve the parent `IsLeast` conjecture.

覆盖素数及证据为：3 (阶2, 余数1)，5 (阶4, 余数0)，7 (阶3, 余数2)，13 (阶12, 余数6)，17 (阶8, 余数6)，241 (阶24, 余数10)；共同周期为24，覆盖全部指数类。

The Lean source defines reusable row, finite coverage, compositeness, coefficient-transfer, and progression theorems, then instantiates them at 271129.

## Verification

- Original import: `FormalConjectures.Wikipedia.SierpinskiNumber`
- Lean 4.33.1; exact local verdict: `accepted`; exit code: 0
- Proof SHA-256: `6ca722fb9088f6cdd33021140c0613207913f2ddc1759bf7b8999604ca53c687`
- No `sorry`, new axiom, or `native_decide`; audited axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`.
- Exact receipt: `verification/local-exact-verdict.json`; mutex runner receipt: `verification/runner-20261201-195142.log.run.json`.
- Cover evidence: `verification/cover-audit.md` and `verification/discovered-cover.json`.

上游比较已知当前 main 与开放 PR #15426 已有专用的 271129 覆盖证明；本稿按独立可复用覆盖证书提交，不宣称首次形式化或解决最小性。

Upstream comparison found an existing specialized 271129 covering proof in upstream main and open PR #15426. This submission is an independent reusable certificate and makes no minimality claim.
