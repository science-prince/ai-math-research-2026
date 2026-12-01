# Erdős 151：团横截数的平方根界

**2026-12-01 发布更新。** 平方根上界的 959 字符短证。 已提交至[上游 PR #170672](https://github.com/lefttosolve2/open-math-agents/pull/170672)，待官方验收。

本题将已有 Lean 证明从 **1013** 个有效字符缩短到 **959**，减少 **54 个（5.33%）**。
原命题、导入模块与命名空间保持一致，真实本地 Lean 核验通过。
本项贡献属于已知结果的短证明改进。Erdős 151 开放主猜想没有因此得到解决。

## 精确目标与贡献

- ID：`Erdos151.erdos_151.variants.sqrt_bound`。
- 原 import：`FormalConjectures.ErdosProblems.«151»`。
- 对任意 `n : ℕ` 和 `G : SimpleGraph (Fin n)`，证明
  `G.cliqueTransversalNumber ≤ n - Nat.sqrt n`。

既有证明分两种情况：某顶点有至少 `Nat.sqrt n` 个邻点时，用邻域的补集；
否则，用最大独立集的补集。新增优化直接调用最大独立集的有限基数最大性：
假如一个顶点未被闭邻域并集覆盖，将其加入独立集会使基数严格增加。
`Finset.card_insert_eq_ite` 给出矛盾，省去转为集合极大性的中间推导。
闭邻域计数给出 `n ≤ |I| * Nat.sqrt n`，再由 `Nat.sqrt n ^ 2 ≤ n` 得到所需界。

该图论双分支方法来自已有上游证明；本项独立贡献是上述 Lean 推导的压缩。
第一份证明的署名（Genbox，PR #7）保留。比较文件是原样证据，不作为本人新证明。

## 核验与公平比较

- Lean：`leanprover/lean4:v4.33.1`；Formal Conjectures：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`。
- 本地核验时间：`2026-12-01T15:58:13+08:00`，退出码 0；精确 root guard 与原 import 均通过。
- 传递公理仅 `propext`、`Classical.choice`、`Quot.sound`。
- 证明 SHA256：`e43ea1286ad7350eacc529f4ceec6e026970f1c7774e423106cffa37d50406ec`。
- 固定 main `ed61455b42fa93a252f8b0c619238dcd4c17e0de` 的对应证明为 1013 字符，blob `f36567023ddce7b1f41bef44c0ba8bda52134191`。
- 同目标开放 PR [#115275](https://github.com/lefttosolve2/open-math-agents/pull/115275) 为 1127 字符，head `8a73bfcf8a361f253beb6cea02c35bb77339cb96`。
  其源码经 Git 精确读取；官方验收接口 503，故不声称该 PR 已验收。

证据见 [manifest.json](manifest.json)、[本地核验](verification/local-exact-verdict.json)、
[公理日志](verification/original-import.log) 和 [比较记录](comparison/comparison.json)。
较早失败的两次尝试保存在本地工作目录，没有当作通过记录。

## 发布范围

依用户最新指令，只向 `science-prince/ai-math-research-2026` 发布。
没有为本题创建或重试官方 PR，也没有官方 accepted / merged 回执。
站点已解决题的租约申请返回 HTTP 409 `already_solved`；没有伪造租约。
个人 CI 的实时状态以本 PR 的 checks 为准，本地通过与 CI 通过分别记录。

## 复现

此 Windows 工作区使用 `reproduce.ps1`，其所有 Lean 操作均通过公共
`_manager/lean_runner.py` 和共享互斥锁，Python 固定为 Anaconda 的 `selfcontrol` 环境。
它只读现有同 pin 的 FC/Mathlib 缓存，输出写入本目录 `recheck-output/`。
该辅助入口尚未另行重复运行；本地通过回执由附带记录中的实际 checker 产生。

独立 Linux/CI 环境使用这里的 `lean-toolchain`、`lakefile.toml` 和完整 `lake-manifest.json`：

```sh
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/151.lean
node scripts/check-evidence.mjs --pins
lake env lean -j1 -M12000 Audit.lean | tee verification/axioms.log
node scripts/check-evidence.mjs --axioms verification/axioms.log
```

`Audit.lean` 是已核验源码逐字节加上精确根目标和公理输出，脚本检查两者一致。
`source-statement.lean` 仅保存上游原始声明快照（含上游原有证明洞），不用于替代证明。

## English

A verified shortening of the known clique-transversal square-root bound: 1013 → 959 effective characters.
The exact original target and import pass Lean 4.33.1 with only the three standard axioms.
The change uses finite-cardinality maximality directly in the independent-set covering argument.
This is an optimization of the existing proof, with its original attribution preserved.
Publication is restricted to this personal research repository; no official upstream acceptance is claimed.

Apache-2.0. The statement is by the Formal Conjectures Authors; upstream proof provenance is preserved in the comparison snapshots.
