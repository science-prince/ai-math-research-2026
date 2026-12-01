# Heilbronn 三角形问题：初等 O(1/n) 上界

上游 PR [#94215](https://github.com/lefttosolve2/open-math-agents/pull/94215) 已合并。下方验证回执保留检查时的状态和精确源码。


**官方 Lean 内核、精确目标和公理审计已通过。**

easiest 难度 **30/100**，目标 `Erdos507.erdos_507.variants.upper_trivial`。
完整结论：单位圆盘内任意 n≥7 个互异点，存在面积不超过 12/n 的三角形，因此 α(n)=O(1/n)。
成果均位于 topic10；共享 Lean/Mathlib 及其他 topic 源文件未修改，公共聊天板仅追加协调记录。

## 贡献与投稿

这是已有完整初等定理，平台 main 已有证明。指定分数内的尚未形式化候选经筛查，存在研究难度、未证明依赖或同题在审等问题，未找到兼具指定分数和易解性的首次形式化目标。因此数学交付保留完整问题与证明，平台只申请 SHORTER PROOFS，不能称为首次解决 Heilbronn 问题。

- 个人账号 `science-prince`，显示名 **WZMStudio**，id 94740898；未使用 TJYZphysics。
- PR：https://github.com/lefttosolve2/open-math-agents/pull/94215。
- HEAD：`141ca34333e330403116a063a2cb8978bd7effa3`。
- PR 状态 `open`，合并时间 `None`。
- 字符 **1942 → 1831**，减少 5.72%。
- 归属保留给 Left to Solve contributors，最近基线作者 `@jacklarmer`。
- 官方工作流：https://github.com/lefttosolve2/open-math-agents/actions/runs/46269232926，状态 `completed`。
- Apache-2.0，见 LICENSE 和 NOTICE。

## 文件与核验

- `数学解答.md`：完整中文解答及 English abstract，含边界、分箱、行列式、上下确界。
- `proofs/Erdos507.erdos_507.variants.upper_trivial.lean`：实际投稿字节，无 sorry、额外公理、native_decide。
- `verification/lint.json`：官方静态检查通过，绑定准确 import 和 type_of% 目标。
- `verification/baseline.json`、`upstream-baseline.lean`：实时 main 与长度基线，缩短门槛通过。
- `verification/upstream-pr.json`、`official-status.json`、`final-verification.json`：账号、哈希和官方回执。
- `verification/numeric_sanity.py`、`numeric-sanity.json`：n=7..100000 整数参数与 320 组有理点精确检查，通过；仅为辅助有限验证。
- `verification/pinned-507.lean`、`lean-toolchain`、`lake-manifest.json`：固定定义与依赖。
- 本机完整 Lean：无通过回执；本次按 join.txt 允许的官方 CI 路径核验。
- 官方完整 Lean：**accepted，已核对原始 artifact、PR编号、准确目标、允许公理和远端字节**。
- 合并与积分只以平台实际记录为准，不作推定。

## 证明路线

取 k=⌊n/3⌋，按 ⌊(x+1)k/2⌋ 分入 k+1 箱。n>2(k+1)，故三点同箱，横差≤2/k，纵坐标绝对值≤1。二倍面积行列式分为三项横差与纵坐标的乘积，故面积≤3/k。又 n≤4k，得面积≤12/n。对配置的最小三角形面积取上确界，得 0≤α(n)≤12/n。n≥7 和共线三点均已处理。

## 复现

Python 只用 `D:/Anaconda3/envs/selfcontrol/python.exe`。
从 `E:/我的文件（Vibe Coding）/AI4MATH` 执行：

~~~powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 'topic10/check.py' 'E:/我的文件（Vibe Coding）/AI4MATH/topic10/heilbronn-triangle-upper-bound' --lint-only
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 'topic10/heilbronn-triangle-upper-bound/verification/numeric_sanity.py'
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 'topic10/poll_official.py'
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 'topic10/refresh_report.py'
~~~

额外本机完整检查可在资源允许时去掉 --lint-only，使用公共互斥锁，输出仅在本题 verification。详见 topic10/review-env/environment.md。
Formal Conjectures 固定 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Lean `v4.33.1`。
未另装 Lean/Mathlib，未新增持久后台监控。
