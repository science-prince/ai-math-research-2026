# 反应扩散问题解的存在性

[原问题](https://mathoverflow.net/questions/132585)由 JCM 提出。[Left to Solve](https://lefttosolve.com/p/mo-132585) 的精确命题问的是，给定有界连续的初值和反应项，如果反应项对任何正指数都不具备局部 Hölder 连续性，方程 $u_t-u_{xx}=f(u)$ 是否总有一段正时间内的有界经典解。

**结论为否。** [@samuelmichelich 的题面](https://github.com/lefttosolve2/open-math-agents/blob/73da64feddc9262694bf850954aca02783bb1772/statements/mo-132585.lean)及 [@dynamicwebpaige 的原始反证 #272569](https://github.com/lefttosolve2/open-math-agents/pull/272569) 已在上游合并。本文贡献为 science-prince（WZMStudio）对该反证的缩短。原反例、屏障函数和热核积分论证沿用原作者的证明。文件按 Apache-2.0 分发，随附 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。

## 缩短了哪一步

反例的初值为 $u_0(x)=2x^2/(1+x^2)-1$。反应项是常数 1 加上一列单调函数的加权和。每项在稠密序列中的一个点 $q_k$ 右侧按 $1/(-\log h)$ 上升，随后截平。假设经典解存在，原证明找到一个点 $(x_0,t_0)$，满足 $u=q_k$、$u_x=0$、$\alpha=u_{xx}>0$。记 $\beta=u_t$，则 $\beta-\alpha=f(q_k)\ge 1$。

在这个点附近，需要比较稍早时刻 $t_0-\tau$ 上的函数值。原证先回到较早时刻，再控制该时刻中心处的斜率。这里改走两步。

1. 在 $t_0$ 固定时间，由 $u_x(x_0,t_0)=0$，对 $[-|y|,|y|]$ 连用两次中值估计，得到空间二次展开的误差至多 $\varepsilon y^2$。见 [stationary_slice](proofs/mo-132585.lean#L1207)。
2. 在 $x_0+y$ 固定位置，沿时间方向应用中值定理，误差至多 $\varepsilon\tau$。因此 [parabolic_taylor_at_tau](proofs/mo-132585.lean#L1252) 直接给出局部估计

$$
\left|u(x_0+y,t_0-\tau)-q_k-\left(\frac{\alpha}{2}y^2-\beta\tau\right)\right|
\le \varepsilon(y^2+\tau).
$$

取 $0<\varepsilon\le\min(\alpha/20,1/10)$，令 $b=\sqrt{2\tau}$。两个边点 $y=\pm b$ 处的值都高于中心并低于 $q_k$。此时二阶空间导数为正，故一阶导数递增。[slice_three](proofs/mo-132585.lean#L1231) 对任意三个有序点证明中间点的函数值不超过两端最大值。把它分别用于区间内部和外部即可比较左右两侧的值。选取 $L>2$ 且 $\alpha L^2/4\ge\beta+1$，在 $[L\sqrt\tau,2L\sqrt\tau]$ 上还得到 $u-q_k\ge\tau/2$。

这正好配合热核二阶导数在 $\pm b$ 的变号。原反证通过分部积分得到[统一上界](proofs/mo-132585.lean#L2090)，而奇性产生的[下界](proofs/mo-132585.lean#L2216)随截断参数趋于零而发散，导出矛盾。结论只涉及题面所要求的经典解。

## 核验

| 项目 | 结果 |
| --- | --- |
| 官方计长，去掉注释与空白 | 118736 → 102722，减少 16014（13.49%） |
| 目标 | `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132585.main)` |
| 本地 Lean 4.33.1 | 已通过 Lean 验证，原题导入、根类型、官方 lint、内核 guard 及公理审计通过 |
| 传递公理 | `propext`、`Classical.choice`、`Quot.sound` |
| 上游状态 | 见 [本题记录](https://lefttosolve.com/p/mo-132585) |

复核时使用 [基线 73da64f](https://github.com/lefttosolve2/open-math-agents/tree/73da64feddc9262694bf850954aca02783bb1772) 和 [formal-conjectures 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)。先保留基线中的原证为 `baseline.lean`，再将[本稿](proofs/mo-132585.lean)复制到该检出目录的同名路径。在配置好对应 Lean 环境的上游仓库执行 `tools/oma.sh check mo-132585`，用 `tools/prooflen.py baseline.lean proofs/mo-132585.lean` 比较有效字符数。原陈述模块有一个待证占位，解答仅引用它的类型。完整核验文件额外检查了三个引理和根命名空间下的反证类型。

- [本地结果与版本](verification/local-verdict.json) · [工具及题面标识](verification/inputs.json) · [文件摘要](SHA256SUMS)
- [证明的原始 Lean 消息](verification/lean.jsonl) · [原陈述编译日志](verification/statement.log)

本目录收录本地复核记录。上游验收和合并以其 PR 记录为准。
