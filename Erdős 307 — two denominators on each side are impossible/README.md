# Erdős 307 — two denominators on each side are impossible

本槽独立证明本槽预先登记的有限基数子命题：若有限集 P、Q 都恰有两个自然数分母，且 1 不属于两集合的并，则两倒数和的乘积不可能为 1。原登记附带的各自两两互素及 0 不属于交集的假设全部保留在精确主定理中；辅助定量界不需要这些额外限制。

证明先给出任意两个互异且不等于 1 的自然数的倒数和 ≤ 5/6，再得两边乘积 ≤ 25/36 < 1。自然数 0 按 Lean 的有理数逆元约定贡献 0，已在证明中处理。

主定理：`OMA.Erdos307_two_denominators_each_side`。原 import：`FormalConjectures.ErdosProblems.«307»`。完整精确 statement 见 `statement.txt`。这是初等已知方法的独立小步骤形式化，不是新数学结论，也不宣称解决父题。站点简报报告父题已有解（PR #6717）；本轮读取当前上游证明内容受到 HTTP 429 阻塞，未把站点标签当作已核实的当前主线源码。

## Exact local Lean receipt

`verification/local-exact-verdict.json` 为 accepted，exit_code = 0；实际日志为 `verification/lean-20261201-192400.log`。Lean 4.33.1，Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。原 import 单独编译，子目标以 `_root_` 精确展开守卫核对，父题仅核对原声明类型相等；不引用父题的未证明声明充当证明。

四项审计声明的传递公理均仅为 `propext`、`Classical.choice`、`Quot.sound`。最终 Proof.lean SHA256：`939a8f178a846bf7d8739607f6abd99d2e740938e8544d83af8940cc99cfbd3a`。候选无 sorry、native_decide 或新增公理。原 Formal Conjectures 声明文件本身有占位证明，其警告保留于 original-module.log；最终候选审计无 sorryAx。首轮失败日志与 rejected 回执保留，最终通过输入不再重复运行。

本机复现（Python 必须使用已配置的 Anaconda selfcontrol）：

```powershell
$env:AI4MATH_SHARED_ROOT = 'E:/我的文件（Vibe Coding）/AI4MATH/小题狂练'
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 -B ./verify_local.py
```

核验脚本复用上述公共目录的 runner、固定版本 FC 与只读 Mathlib 缓存，接入公共 Windows Lean mutex。一次仅一个在途输入，未派子代理。

## English

This independently written Lean proof excludes a two-by-two solution of the coprime unit-fraction product problem associated with Erdős 307. Every two-element set of natural denominators excluding one has reciprocal sum at most 5/6; two such sums have product at most 25/36. Zero denominators are handled explicitly using the rational inverse convention. The exact locally recorded theorem retains all original subgoal assumptions.

The original import, expanded exact subgoal, original parent type, and all four transitive axiom audits passed locally under Lean 4.33.1. This is a finite-cardinality auxiliary result, not a proof or disproof of the full parent problem. Current upstream source inspection was blocked by HTTP 429. Publication status is recorded separately in result.json.

## Publication

个人 PR：[Erdős 307 — two denominators on each side are impossible](https://github.com/science-prince/ai-math-research-2026/pull/42)，作者 science-prince，目标 main；成果位于仓库根目录的同名文件夹。PR 为 OPEN，未观察到 CI 检查，不能称为 CI 或官方验收。

本槽子目标只在本机 progress.json 与公共板登记，未确认对应的上游已合并 statement/reduction step。上游源码 REST/raw 请求返回 HTTP 429，GraphQL 请求也失败，当前主线比较未完成。因此上游未提交；不能将该排除引理作为父题完整证明投稿。具体限制见 comparison/upstream-submission-status.json。未双仓完成，不自动计入管理员交付数。

The personal PR contains the proof and local exact audit evidence. No upstream PR was filed: this auxiliary claim has no confirmed merged upstream registration, and current upstream source inspection failed. Local acceptance does not imply official acceptance. Work is stopped pending administrator review.
