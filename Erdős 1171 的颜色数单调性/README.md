# Erdős 1171 的颜色数单调性

[![Lean verification](https://github.com/science-prince/ai-math-research-2026/actions/workflows/topic3-lean.yml/badge.svg)](https://github.com/science-prince/ai-math-research-2026/actions/workflows/topic3-lean.yml)

一份已有单调性引理的更短 Lean 4 证明，由 **science-prince** 提交。
该项目对应 Left to Solve 的 **SHORTER PROOFS**，保留了原命题的完整量词及两个独立 universe。

**A shorter, kernel-checked proof of the existing colour-count monotonicity lemma for Erdős 1171.**
The exact upstream target is preserved. The first-solve attribution remains with the original upstream proof.

## 证明了什么

目标：`Erdos1171.erdos_1171.variants.mono_k`。

设 $j\le k$。如果对 $\omega_1^2$ 上点对的任意 $(k+1)$ 色染色，都能找到颜色 0、
序型 $\omega_1\cdot\omega$ 的点集，或某个非零颜色的三点团，那么 $(j+1)$ 色版本也成立。

证明将较少的颜色保值嵌入较多的颜色，排除没有出现过的新增颜色，再保留相应单色点集。
Lean 代码还处理了原声明中假设和结论之间的 universe 迁移。

完整中文推导见 [PROOF.md](PROOF.md)，形式化代码见 [Proofs/Erdos1171MonoK.lean](Proofs/Erdos1171MonoK.lean)。

## 已完成的上游验收

- [上游 PR #78910](https://github.com/lefttosolve2/open-math-agents/pull/78910)。
- [官方 check-proof run 46248725175](https://github.com/lefttosolve2/open-math-agents/actions/runs/46248725175)：**accepted**。
- 原证明计数字符 **1905**，本证明 **1791**；减少 **114（5.98%）**。
  计数排除注释和空白。
- 公理审计仅包含 `propext`、`Classical.choice`、`Quot.sound`。
- [官方原始 verdict](verification/upstream-verdict.json) 与 [出处和源码哈希](verification/provenance.json) 随本目录保存。

本项目的 Lean 文件与该次上游提交的证明字节一致，文件位置改为标准 Lake 模块路径。
本项目的 CI 另外复核独立项目的构建、原题目标与公理。
上游 PR 的实时合并状态以其页面为准，验收记录不代表已经取得站点积分。

## 复现

依赖：Git、[elan](https://github.com/leanprover/elan)；Lean 版本由 `lean-toolchain` 自动选择。

```bash
git clone https://github.com/science-prince/ai-math-research-2026.git
cd 'ai-math-research-2026/Erdős 1171 的颜色数单调性'
lake exe cache get
bash scripts/verify.sh
```

Windows PowerShell：

```powershell
git clone https://github.com/science-prince/ai-math-research-2026.git
Set-Location 'ai-math-research-2026/Erdős 1171 的颜色数单调性'
lake exe cache get
.\scripts\verify.ps1
```

首次运行下载 Lean/Mathlib 缓存，默认检查以单线程构建。
脚本检查证明的 SHA-256，编译 Lake 项目，在根命名空间重新核对原题类型，
再审计 `OMA.solution` 的传递公理。任一检查失败都会返回非零状态。

固定版本：

| 组件 | 版本 / commit |
| --- | --- |
| Lean | `v4.33.1` |
| formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

`lake-manifest.json` 锁定所有传递依赖；构建产物留在 `.lake/`。

## 出处与许可

本证明在既有上游证明上精简了颜色嵌入的界证明及序同构的构造。
原证明和其署名见[修改前的固定版本](https://github.com/lefttosolve2/open-math-agents/blob/f34a1e1de3b0405351808edafce98196aabed846/proofs/Erdos1171.erdos_1171.variants.mono_k.lean)。
原题形式化来自 [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1171.lean)。

代码采用 [Apache License 2.0](LICENSE)；上游说明保留在 [NOTICE](NOTICE)。
