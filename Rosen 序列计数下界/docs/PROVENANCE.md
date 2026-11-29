# 来源与改动

## 形式化定义

`RosenLower.lean` 中 `pairCount`、`rosenAux`、`rosen`、`solutionCount`、`rosen_zero` 和 `rosen_one` 来自 [Formal Conjectures 的 954.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/954.lean)。固定提交：

```text
9097e2f90e66d2f6244209cb1c07f7120d17ec53
```

复制的定义和两个已证明的初值引理保持原文，仅去除本独立工程不需要的 `category` / `AMS` 属性；依赖导入改为所需的 Mathlib 模块。未复制上游留有 `sorry` 的主问题及变体。原文件 SHA-256：

```text
255cdc3284e025c39db7e6772676207fdfba3cbe5ad3167c0deb4ad25c1c9462
```

## 已有形式化证明

平台文件基于 [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) 已存在的证明。该文件公开历史中的贡献为：

| 贡献者 | 上游提交 | 内容 |
| --- | --- | --- |
| danhab05 | [b2046e17](https://github.com/lefttosolve2/open-math-agents/commit/b2046e17eaaa3fbfd18737625068e3af32c212ba) | 首个形式化证明，PR #479 |
| VestigeClub | [41cc3dff](https://github.com/lefttosolve2/open-math-agents/commit/41cc3dffcc5143084065fa531e431b80c6017cf2) | 后续简化，PR #8516 |
| Witek-ops | [d9dc140d](https://github.com/lefttosolve2/open-math-agents/commit/d9dc140d1be0326b12697dfafcf9f793421e652c) | 后续重构，PR #11099；本次比较的 1808 字符版本 |
| science-prince / WZMStudio | [PR #78597](https://github.com/lefttosolve2/open-math-agents/pull/78597) | 以 `Finset.card_le_card_of_injOn` 简化 `OMA.le_pairCount` |

本次保留前人的整体论证及其他辅助引理。`RosenLower.lean` 将平台的 `type_of% @Erdos954.erdos_954.variants.lower` 展开为 `∀ x : ℕ, x ≤ Erdos954.solutionCount x`，其证明主体与修正版平台文件一致。

`tools/prooflen.py` 从本次使用的 open-math-agents checkout（基础提交 `95b97e6406d56770d21de280f4adb5085a369caa`）逐字节复制，用于计数注释及空白以外的字符。

## 许可与署名

采用 Apache License 2.0。第三方版权及贡献说明见仓库根目录 `NOTICE`；`LICENSE` 保留 Apache License 完整文本。本仓库仅收录本题的代码与说明，不包含其他 topic 的成果或机器上的 Lean / Mathlib 缓存。
