# Erdős 359 — isGoodFor 1 low values

## English

This directory records an exact Lean 4.33.1 re-verification of `Erdos359.erdos_359.variants.isGoodFor_1_low_values`. The proof preserves the original import `FormalConjectures.ErdosProblems.«359»` and proves the exact root target `type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values`.

The proof establishes the first eight terms `1, 2, 4, 5, 8, 10, 14, 15` by finite computation of the prefix certificate and a prefix uniqueness argument. The guarded check compiled with exit code 0 and reported only `propext`, `Classical.choice`, and `Quot.sound` in the axiom audit. No `sorry`, `native_decide`, or extra axiom occurs in `Proof.lean`.

This is a reproducibility submission. The counted proof length is 1257 characters, versus 1233 in the cached prior proof, 1126 in the recorded main proof, and 1044 in the recorded open shorter-proof PR. It therefore does not claim a strict improvement or a new mathematical result. Credit remains with the original formalization and prior proof authors.

Reproduce with the pinned Lean 4.33.1 environment and the public mutex runner:

```powershell
$env:LEAN_PATH = '<pinned FormalConjectures build and package Lean paths>'
D:/Anaconda3/envs/selfcontrol/python.exe -B -X utf8 E:/.../小题狂练/_manager/lean_runner.py --lean --cwd . --log verification/exact-final.log --timeout 400 --wait-timeout 5400 -- -j 1 verification/guarded.lean
```

The exact command record, output, axiom audit, and comparison are under `verification/`.

## 中文

本目录记录 `Erdos359.erdos_359.variants.isGoodFor_1_low_values` 的 Lean 4.33.1 精确重核验。证明保留原始导入 `FormalConjectures.ErdosProblems.«359»`，并通过精确根目标 `type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values`。

证明通过有限前缀证书和前缀唯一性论证得到前八项 `1, 2, 4, 5, 8, 10, 14, 15`。带 root guard 的核验 exit code 为 0；公理审计仅报告 `propext`、`Classical.choice`、`Quot.sound`。`Proof.lean` 不含 `sorry`、`native_decide` 或额外公理。

这是可复现性提交。计数证明长度为 1257 字符，缓存的既有证明为 1233，记录的主线证明为 1126，记录中的开放短证明 PR 为 1044。因此本提交不宣称严格缩短，也不宣称新的数学结果；保留原形式化及既有证明作者署名。

完整命令、编译输出、公理审计和对比数据均在 `verification/` 中。
