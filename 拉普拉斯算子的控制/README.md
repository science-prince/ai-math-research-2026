# 拉普拉斯算子的控制

在区间 $(0,1)$ 上，即使光滑紧支撑函数 $W_n$ 以任意指定的正误差上界逼近 $W$，仍能让二阶导数的平方积分逐项超过任意给定的阈值。这里逼近采用 $H^1$ 范数。这个一维反例已经足以否定一般的统一控制。

这是 [Left to Solve 的原命题](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/statements/mo-132087.lean) 的 Lean 短证。按官方 [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/tools/prooflen.py) 排除注释和空白后，[主线稿](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/proofs/mo-132087.lean) 为 7,276 字符，[本稿](proofs/mo-132087.lean) 为 4,335 字符，减少 2,941 字符（40.42%）。

## 用一次伸缩同时完成两个估计

取光滑截断函数 $b$，它支撑在 $[1/4,3/4]$ 内，且在 $1/2$ 附近恒为 $1$。记 $f(x)=b(x)x^2$，并写 $E(g)=\int_{\mathbb R}|g|^2$。由于 $f''(1/2)=2$ 且 $f''$ 连续，$E(f'')>0$。

对任意 $r>1$ 取 $v_r(x)=f(rx)/r$。它的支撑落在 $[1/(4r),3/(4r)]\subset(0,1)$，所以在区间上的积分就等于全实轴上的积分。求导并换元得到

$$
\|v_r\|_2^2=\frac{E(f)}{r^3},\qquad
\|v_r'\|_2^2=\frac{E(f')}{r},\qquad
\|v_r''\|_2^2=rE(f'').
$$

令 $U=W+v_r$。用 $a^2\le 2((a+c)^2+c^2)$ 逐点比较二阶导数再积分，得到 $\|U''\|_2^2\ge rE(f'')/2-\|W''\|_2^2$。因此给定 $\varepsilon>0$ 和实数 $B$，只需选择

$$
r>\max\left\{1,\frac{E(f)+E(f')}{\varepsilon^2},\frac{2(B+\|W''\|_2^2)}{E(f'')}\right\}.
$$

此时 $\|U-W\|_{H^1}^2\le\varepsilon^2$ 且 $\|U''\|_2^2>B$。逐项取 $\varepsilon_n,B_n$ 就得到第一部分。若存在题设的统一上界函数 $\Phi$，取 $W=0$、$\varepsilon_n=1/(n+1)$ 并令 $B_n=\Phi(0,0,\varepsilon,n)$，在 $n=0$ 已经矛盾。

主线证明把中心平移到区间内部，并另选振幅。本稿将整个初始支撑放进区间后直接绕原点收缩，省去平移与振幅参数。引理 `diff` 和 `mass` 给出伸缩公式，`compare` 只要求比较式右边的被积函数在区间上可积，`perturb` 把两个估计合成逐点构造。

## 核验记录

已通过 Lean 验证。唯一导入为 `OMAStatements.S_mo_132087`，根声明为 `theorem OMA.solution : type_of% @OMA.S_mo_132087.main`。Lean 4.33.1 对原文写出的命题和根声明均完成类型核对，官方 `#oma_guard` 通过。公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。题面模块保留上游待证声明，本证明只读取其类型。

[核验摘要](verification/audit.json) 记录依赖版本、源码摘要、计数和检查结果。[Lean 原始消息](verification/lean.jsonl) 保留两次类型输出、guard 回执和公理报告。本地核验与平台验收、PR 合并分别记录。

独立复核时，检出 [上游固定版本](https://github.com/lefttosolve2/open-math-agents/tree/bb1fdc74075a78a9928903b15f9802b2c085048d)，将本目录的 `proofs/mo-132087.lean` 替换到相同路径。使用摘要所列的 formal-conjectures 和 Mathlib 版本，在独立环境按 [官方检查脚本](https://github.com/lefttosolve2/open-math-agents/blob/bb1fdc74075a78a9928903b15f9802b2c085048d/tools/check.sh) 运行 `tools/check.sh proofs/mo-132087.lean verdict.json`。比较长度时把替换前后的文件依次传给 `tools/prooflen.py`。

## 独立验证

在本题目录使用 Lean 4.33.1 及清单锁定的 Mathlib 运行以下命令。已有匹配缓存时可跳过第一行。

~~~bash
lake exe cache get
lake env bash verify.sh
~~~

脚本校验文件摘要，将[上游题面原件](verification/upstream/mo-132087.lean.txt)在临时目录中编译为唯一导入模块，随后重建与本机已验证版本逐字相同的检查文件。原件含上游待证声明的占位，检查只引用它的类型。脚本还从原件抽取完整命题，用独立的 Lean 示例验证两部分结论，并核对官方 guard 和公理输出。只运行 `bash verify.sh --prepare` 即可在离线状态检查文件与重建结果，无需启动 Lean。

可分别查看[上游短证 PR #285863](https://github.com/lefttosolve2/open-math-agents/pull/285863) 和[本题独立 CI](https://github.com/science-prince/ai-math-research-2026/pull/144/checks)。两处的检查与合并状态独立。

## 署名和许可

[Clement 在 MathOverflow 提问](https://mathoverflow.net/questions/132087)。[CydeWeys](https://github.com/lefttosolve2/open-math-agents/pull/170289) 提交原始陈述和首证。[julianibarz](https://lefttosolve.com/r/24708#proofs/mo-132087.lean) 的伸缩法是本稿的直接基础。WZMStudio（science-prince）使用 Codex 完成这次缩短。此前的[正弦振荡稿](https://github.com/science-prince/ai-math-research-2026/pull/72) 保留在原路径。Lean 代码按 [Apache 2.0](LICENSE) 发布，保留[上游声明](NOTICE)。
