# Nisan 布尔函数的敏感度 · Nisan sensitivity

本目录完整证明：当 n>0 且 4 整除 n 时，Nisan 布尔函数的敏感度恰为 n/2+2。函数仅在输入汉明重量为 n/2 或 n/2+1 时取 1。

**这是已有结果的更短形式化证明，不是首次证明或解决一般猜想。** 原证明署名 niclorusso，现已保留。本次改进只简化接受层的算术和类型转换：官方有效长度从 **2091 减至 1901 字符，减少 190 字符（9.09%）**。

- **官方状态：ACCEPTED；本仓库独立工程 CI：SUCCESS。** [验收证据](docs/VALIDATION.md)。平台 PR 当前待自动合并，未声称已获站点积分。
- 平台提交：[PR #81703](https://github.com/lefttosolve2/open-math-agents/pull/81703)。
- 原平台提交 commit：`f9421025b3819410bf2bc0533118143350095cd6`。
- [完整数学说明 / Mathematical argument](docs/MATHEMATICS.md)。
- [来源及署名 / Provenance](docs/PROVENANCE.md)。
- [验证范围及结果 / Validation](docs/VALIDATION.md)。

## 文件

| 文件 | 用途 |
|---|---|
| [NisanSensitivity.lean](NisanSensitivity.lean) | 可独立构建的完整证明；复制固定上游定义，明确写出同一完整命题 |
| [平台原文件](proofs/StrongSensitivityConjecture.nisanExample_sensitivity.lean) | 保留原始 import 与 type_of% 精确目标，逐字对应平台提交 |
| [verification/AxiomAudit.lean](verification/AxiomAudit.lean) | 复核独立工程目标，输出 OMA.solution 的全部公理依赖 |
| [verification/](verification/) | 长度、静态检查、独立审查和实际编译证据 |
| [scripts/verify.sh](scripts/verify.sh) / [verify.ps1](scripts/verify.ps1) | Linux/macOS 与 PowerShell 验证入口 |

## 复现

依赖固定为 Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，完整依赖锁定见 lake-manifest.json。安装 Git 和 elan 后：

```bash
git clone https://github.com/science-prince/ai-math-research-2026.git
cd 'ai-math-research-2026/Nisan 布尔函数的敏感度'
lake exe cache get
bash scripts/verify.sh
```

Windows PowerShell 最后一步用 `./scripts/verify.ps1`。首次下载需要数 GB 空间。脚本验证完整命题并拒绝三项标准公理以外的依赖。

## English

For every positive multiple n of four, this project proves that the Boolean function accepting exactly Hamming weights n/2 and n/2+1 has sensitivity n/2+2. The proof computes every sensitive Hamming layer, establishes the upper bound, and constructs a weight-n/2+2 input attaining it.

This contribution shortens an existing formal proof while retaining its original author's credit. It changes only acceptance-layer normalization. The standalone theorem and the original platform-import submission are supplied separately, and their verification scopes are explicitly recorded. The official original-import/root-target check accepted the proof, and this repository's independent Linux CI passed. The platform PR was still awaiting automatic merging when recorded; no awarded points are claimed.

Apache License 2.0. See [NOTICE](NOTICE) for the upstream source and retained attribution.
