# Brocard 有限前段的短证明

**2026-12-12 投稿核对。** 有限前段短证明的[官方 PR #165921](https://github.com/lefttosolve2/open-math-agents/pull/165921) 已验收并合并。

**2026-12-01 发布更新。** `Brocard.brocard_conjecture.R2.H1` 的有限前段短证。 已提交至[上游 PR #165921](https://github.com/lefttosolve2/open-math-agents/pull/165921)，待官方验收。

这是已证明步骤 `Brocard.brocard_conjecture.R2.H1` 的短证改进，
覆盖零起始素数指标 `1 ≤ n < 40` 的全部 39 个区间。**不解决无限尾部
或完整 Brocard 猜想，不声称新的数学发现。**

`Candidate.lean` 保持官方原始导入和准确目标；原素数表及每个区间的四素数
见证保留 `@dogaozden` 署名。修改使用统一的有限集基数/包含关系证书。
官方 `tools/prooflen.py` 计数：main 为 9351，候选为 1842，减少 7509
（80.30%）。已审读的三个同文件开放 PR 最短为 3915。

## 验证与复现

- `Standalone.lean` 复制固定版本的准确 H1 定义，并另行检查完整展开后的
  量词、开区间和四素数计数目标；独立 Mathlib 核验已退出 0。
- `ExactAudit.lean` 是原始导入环境下的审计：同时检查根命名空间 H1 和
  `type_of% (@_root_.Brocard.brocard_conjecture n h)`，并打印传递公理。
  原始导入编译及两个目标检查均已退出 0，传递公理仅为 `propext`、
  `Classical.choice`、`Quot.sound`。见 `ExactAudit.log`、
  `exact-audit-receipt.json` 和 `verification.json`；环境失败的早期试验
  不作为通过证据。这是直接 Lean 检查，不冒称官方 checker verdict。
- Lean 固定为 4.33.1，Mathlib 固定为
  `0df444a360eaa60ab8c11dca51a86af692955474`，与相邻的大间隙项目共用
  已提交的依赖锁。Formal Conjectures 原始导入版本为
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。

在相邻项目先准备 Mathlib 后，可从本目录运行：

```bash
bash scripts/verify.sh --recorded-only
# 准备依赖一次：
(cd '../Brocard 猜想的大间隙障碍' && lake exe cache get)
# 编译展开目标并在 Lean 内审计 OMA.solution 的全部传递公理：
bash scripts/verify.sh
```

上述独立 CI 检查 `Standalone.lean`，不冒称执行了官方原始导入检查器。
原始导入目标由保存的本地精确审计另外核实；未来官方 verdict 必须单独记录。
本地脚本默认单线程、7000 MB 上限；公开 Linux CI 为完整表证书设置
`BROCARD_LEAN_MEMORY_MB=12000`。先前 7000 MB 托管检查在表证书处
触发内存上限，并被公理检查拒绝；未把那次失败计为通过。

## 投稿与许可

个人 fork 分支为 `oma/Brocard.brocard_conjecture.R2.H1-shorter`，基于
upstream main `a744c8c505b50468e0e4c7b16082c74003680e27`。
fork commit 为 `caddac448b98405d3afef4c996335b73d86db99d`，仅改一个证明文件。
归档保留已编译的原始 Windows CRLF 字节；fork 的 Git blob 使用 LF。
已逐字节核对二者仅换行不同，两个 SHA-256 分别记录在 `verification.json`。
截至 2026-12-01 14:04（UTC+8），官方 PR 创建接口仍返回 HTTP 502；
随后按完整 head 分支查询得到空列表。目前未取得官方 PR 或 accepted/merged。
研究仓库 PR 不等同于官方解题记录。

本目录证明及衍生材料使用 Apache-2.0，见 `LICENSE`、`UPSTREAM_NOTICE`
与 `NOTICE`；不适用相邻独立辅助定理实现的 MIT 许可。
