# Erdős 366：任意 fullness 阈值的乘积等价式

**2026-12-01 发布更新。** `Erdos366.erdos_366.R1.H1.R1.H2` 的独立证明，公开仓库保留可复用通式和本机审计。 已提交至[上游 PR #170672](https://github.com/lefttosolve2/open-math-agents/pull/170672)，待官方验收。

本项是已知素因子指数论证的独立 Lean 形式化与推广，不是 Erdős 366 原存在性猜想的新解。
唯一源题是 [Erdos366.erdos_366](https://lefttosolve.com/p/Erdos366.erdos_366)，
唯一平台步骤是 [Erdos366.erdos_366.R1.H1.R1.H2](https://lefttosolve.com/p/Erdos366.erdos_366.R1.H1.R1.H2)。
同一项成果只计一次，辅助引理不另计。

## 贡献与作用

设 `n,b,q,k : ℕ`，`n>0`、`Squarefree b`、`q≠0` 且 `n+1=b*q²`。
`Nat.Full k m` 表示每个整除 `m` 的素数 `p` 都满足 `p^k ∣ m`。
本稿证明了完整的充要条件

\[
 k\text{-Full}(n)\;\land\;(2k-1)\text{-Full}(n+1)
 \quad\Longleftrightarrow\quad
 k\text{-Full}\bigl(n(bq)\bigr).
\]

这里的减法是自然数截断减法，因此 `k=0` 时上端阈值为零。
Lean 声明为 `Erdos366.PowerfulProduct.full_product_equivalence`。
`k=2` 恢复平台原始 H2；`k=3` 给出相邻 3-full／5-full 数对的同类转换。
这一等价式允许在平方自由分解后，把两个端点条件合为一个乘积条件，适用于相邻强素因子重数的搜索。

独立的核心推广是

\[
 k\text{-Full}(bq)\quad\Longleftrightarrow\quad
 (2k-1)\text{-Full}(bq^2),
\]

声明 `squarefree_full_transfer`。它只要求 `Squarefree b` 与 `q≠0`。
原 2-full／3-full 情形及相邻数存在性分别处理；本项没有给出任何满足原猜想的数对。

## 证明

对任意素数 `p`，记 `e=v_p(b)`、`f=v_p(q)`。平方自由性给出 `e≤1`。
`bq` 与 `bq²` 的素因子指数分别为 `e+f`、`e+2f`。
按 `e=0` 或 `e=1` 分类，可得

`e+f=0 ∨ k≤e+f ↔ e+2f=0 ∨ 2*k-1≤e+2f`。

Lean 用 `omega` 检查此整数等价式，对全部自然数 `k` 生效。
由于 `bq ∣ n+1`，`n` 与 `bq` 互素。因此乘积中任一素数只来自一个因子，
`k.Full (n*(b*q))` 等价于 `k.Full n ∧ k.Full (b*q)`，再使用上述转换即可。

## 当前 main 与投稿比较

已读取的 upstream main 是 `acbc019d7793b39a45a1fa7b7c6d19d0a94a047e`。
虽然网站步骤 API 显示 `solved=false`、`solution=null`，原 reduction 内已存在
`twist_endpoint_reconstruction : H2`。因此不把网站未关闭状态当成“尚无证明”。

| 比较对象 | 实际内容 | 本稿区别 |
|---|---|---|
| main 的 `twist_upper_full_iff` 与 `twist_mixed_full_iff` | 固定的 2-full／3-full 情形 | 任意自然数 `k` 与 `2*k-1` |
| PR #161510，AhmAbd | 直接引用 `twist_endpoint_reconstruction` | 独立证明通式后导出 H2 |
| PR #161538、#99330，shakayami | 同样引用既有 H2，附解释 | 独立证明通式后导出 H2 |

这些 PR 的固定 head、blob、源码 SHA256 见 `comparison/comparison.json`；原文也已保存。
本项不声称比已有一行引用更短，也不声称首次证明 H2。
推广已在阅读这些证明正文之前独立写出并通过第一轮 Lean；记录见 `independent-proof.md` 和 `verification/Proof-draft-01.lean`。
数学论证是初等的，未作新数学结果或优先权声明。

## 核验与复现

- Lean：`leanprover/lean4:v4.33.1`。
- Formal Conjectures：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- Mathlib：`0df444a360eaa60ab8c11dca51a86af692955474`。
- `Proof.lean` 保留原 import `OMAReductions.R_Erdos366_erdos_366_R1_H1_R1`。
- `OMA.solution` 使用原 H2 类型；末尾有 `_root_` 守卫与完整展开类型守卫。
- 五个声明均执行 `#print axioms`，只接受 `propext`、`Classical.choice`、`Quot.sound`。
- 原始上游猜想文件包含其原有未证明声明；本稿及被审计定理不得依赖 `sorryAx`。

2026-12-01 的本机精确核验 accepted，最终 Lean 进程 exit 0，持锁运行 97.593 秒。
准确记录见 `verification/local-exact-verdict.json` 与 `verification/exact.log`。
`source-hashes.sha256` 固定所有编译输入。原 reduction 副本未修改，保留来源及许可。

在该共享 Windows 主机，使用已配置的 Anaconda `selfcontrol` 环境：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 ./verify_local.py `
  --shared-root 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练'
```

该入口只读复用共享缓存，所有 Lean 子进程通过 `_manager/lean_runner.py` 和公共 mutex。
它将原 import 编译产物写入本目录 `.build`，不写共享缓存。

独立 Linux/macOS 环境需安装 elan 与 Anaconda `selfcontrol` 环境，然后执行：

```bash
bash scripts/verify.sh
```

此入口根据完整依赖锁取得固定版本，构建原导入链，再检查同一 `Proof.lean` 及其公理日志。
本次实际运行的是上述 Windows 缓存复用路径；没有声称另做了干净 Linux 构建或个人 CI 验收。

## 发布范围

仅向 `science-prince/ai-math-research-2026` 的 `Erdős 366 的强力数乘积等价/` 发布。
首次归档时的发布回执记录为 `official_status=not_required_per_user`。
作者身份为 WZMStudio，GitHub `science-prince`，id `94740898`。
个人投稿：[PR #29](https://github.com/science-prince/ai-math-research-2026/pull/29)，已合并。
源码提交：`a326e48c50707201fa74f539c24308e5c7b81421`。远端 `Proof.lean` 逐字节匹配本机 accepted 版本。
SHA256：`47e0f817fe90c860dce411a0af89e791bc548ac685d1afd9b32bb6b7e4a0eaac`。真实回执在 `publication/`；个人 CI 查询为零条运行，未设置此题独立 workflow。

## English abstract

We independently formalize and generalize the squarefree-product equivalence underlying
Erdős 366 step `Erdos366.erdos_366.R1.H1.R1.H2`. For every natural threshold `k`,
if `n>0`, `b` is squarefree, `q≠0`, and `n+1=bq²`, then `n(bq)` is `k`-full
if and only if `n` is `k`-full and `n+1` is `(2k−1)`-full (truncated subtraction).
The proof separates coprime factors and compares prime exponents `e+f` and `e+2f`
with `e∈{0,1}`. The existing upstream result and related PRs cover `k=2`;
our contribution is the independently proved uniform threshold theorem, not a shorter
wrapper or a first proof of the old step. The original existence problem remains unresolved.
Exact original-import/root-namespace checks and transitive axiom audits accompany the source.
The work is published only to the owner's research repository under Apache-2.0.
