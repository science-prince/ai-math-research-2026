# 二项式系数的素性判定同余式

记 $B(n)=\binom{3n}{n}$。Gary Detlefs 在 [OEIS A005809](https://oeis.org/A005809) 提出的猜想是，对每个整数 $n>1$，

$$B(n)\equiv3\pmod{n^3}\quad\Longleftrightarrow\quad n\text{ 是奇素数}.$$

**原题未解。已完成等价归约。** [Lean 文件](./oeis-a005809.R3.lean) 已通过 Lean 验证。H1、H2 仍待证明。文件中 `main` 从二者推出原题，`necessary` 从原题推出二者。下面的模 9 判别、3 的倍数分类和素数模数转换均不依赖这两个条件。

## 模 9 如何识别 3 的幂

对每个正整数 $n$，`mod_nine_iff` 给出

$$B(n)\equiv3\pmod 9\quad\Longleftrightarrow\quad n=3^k\quad(k\ge0).$$

写 $t=n-1$，有 $B(n)=3\binom{3t+2}{t}$。令 $A(t)=\binom{3t+2}{t}$，$C(t)=\binom{3t+1}{t}$。Lucas 定理让我们从最低位起读 $t$ 的三进制数字。若 $t=3u+r$，递推关系如下，表内均取模 3。

| 低位 $r$ | $A(t)$ | $C(t)$ |
|---|---|---|
| 0 | $B(u)$ | $B(u)$ |
| 1 | $2C(u)$ | $C(u)$ |
| 2 | $A(u)$ | 0 |

$B(0)=1$，正指标的 $B(u)$ 均为 3 的倍数。于是 $C$ 只能取 0 或 1。如果 $t>0$ 且 $A(t)=1\pmod3$，低位只能是 2，去掉这一位后条件保持不变。逐位剥离得 $t=3^k-1$。反向可由同表读出，Lean 中沿用素数提升公式。

若 $3\mid n$ 且原检验成立，模 9 判别迫使 $n=3^k$。当 $k\ge2$，提升给出 $B(3^k)\equiv B(9)\equiv84\pmod{729}$，与原检验要求的余数 3 冲突。因此 **正的 3 的倍数中，恰好只有 3 通过**。见 `multiples_of_three`。

## 把素数幂的模数从六次降到四次

对素数 $p\ge5$，令 $w_i=(i(p-i))^{-1}$，$S=\sum_{1\le i<p} w_i$，$V=\sum_{1\le i<p}w_i^2$。证明中先在模 $p^6$ 的环里计算逆元，再投影到模 $p^4$ 的环。`paired_criterion` 证明

$$B(p)\equiv3\pmod{p^6}\quad\Longleftrightarrow\quad D_p=S-3p^2V\equiv0\pmod{p^4}.$$

取 $B(p)/3=\prod_{1\le i<p}(1+2p/i)$ 的平方，将第二份乘积的下标改为 $p-i$。一对因子相乘恰是 $1+6p^2w_i$。令 $t=p^2$，在模 $p^6$ 下 $t^3=0$，展开至二次即得精确分解

$$B(p)^2-9=54t(S-3tV)(1+3tS)\pmod{p^6}.$$

因 $B(p)+3\equiv6\pmod p$，它与 54 和 $1+3tS$ 都可消去。剩余的 $p^2$ 贡献了模数中少掉的两次幂。`below_128` 用内核算术检验了 $5\le p<128$ 的全部 123 个整数。结合已有的提升定理，`primePower_criterion` 证明 **H1 等价于所有指数至少为 2 的素数幂都不通过原检验**。若 H1 失败，反例可直接取为相应的 $p^2$。

## 两个尚未解决的条件

- **H1** 要求每个 $p\ge128$ 的素数都满足 $D_p\ne0\pmod{p^4}$。模数降低后仍需控制高阶抵消。
- **H2** 只考虑有至少两个不同素因子、与 3 互素的 $n>1$。对每个 $p\mid n$，$n+2n$ 在 $p$ 进制下不得进位。对每个奇素因子，写 $e=v_p(n)$、$m=n/p^e$，还须满足 $m>11$、$p<2^m$ 和 $B(m)\equiv3\pmod{p^3}$。这里 $p^3+3\le B(m)<2^{3m}$ 给出严格上界。剩下要证明至少有一个素因子使得下式失败，其中 $c_2=1+2^{3e-1}$，奇素数的 $c_p=1$。

$$B(n/p)c_p\equiv3\pmod{p^{3e}}.$$

这个条件只比较更小下标的二项式系数。多个素因子的局部检验能否同时成功，仍是难点。

## 验证与复现

[上游 PR #285714](https://github.com/lefttosolve2/open-math-agents/pull/285714) 的 [官方检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49120193726/job/151099513207) 已验收本次 R3 归约。可对照[官方判定](./official-verdict.json)和[提交与工件摘要](./official-verified.json)核对两个假设和目标。该回执只记录检查结果，合并状态以 PR 页面为准。

在已安装 elan、Bash、curl、jq 和 coreutils 的 Linux 环境中，进入本目录运行以下命令。

```bash
lake exe cache get
lake env bash verify.sh
```

[验证脚本](./verify.sh) 校验本目录文件，按固定提交取回题面，并用[本地副本](./oma_guard.lean.inc)载入[上游官方 guard](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/tools/oma_guard.lean)。副本逐字节保留原文件及其 Apache-2.0 许可。脚本分别校验两者的哈希，重建本地实测的审计文件。若已下载[原题面](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/statements/oeis-a005809.lean)，可将它放在本目录的 `.verify/OMAStatements/S_oeis_a005809.lean` 供离线使用。它编译原模块，核对两个方向的类型、guard 及九条公理报告。原模块会产生题面占位警告。专用 CI 在本题目录和对应工作流变更时执行同一脚本。

- 本地用 Lean 4.33.1、formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。原导入为 `OMAStatements.S_oeis_a005809`，根归约为 `OMA.R_oeis_a005809_R3.main`。原题模块中用于注册题目的占位没有进入归约的证明依赖。
- [回执](./local-verdict.json) 记录源文件哈希、上游版本、官方 lint、guard 和公理检查。共核对 8 个公开辅助定理和归约主定理，公理限于 `propext`、`Classical.choice`、`Quot.sound`。见 [Lean 日志](./lean.jsonl) 和 [校验和](./SHA256SUMS)。
- 在已按 [Left to Solve](https://lefttosolve.com/join.txt) 配置依赖的 [上游检出](https://github.com/lefttosolve2/open-math-agents/tree/75fdddd41954a6a56f0435bb98f3950a2d11dee1) 中，把同名 Lean 文件放在 `reductions/`，运行 `tools/check.sh reductions/oeis-a005809.R3.lean` 可重新走官方检查。
- [crosscheck.py](./crosscheck.py) 仅使用 Python 标准库。以 Python 3.10 或更高版本运行，在当前目录生成 [crosscheck.json](./crosscheck.json)。精确计算覆盖 $2\le n\le10000$ 的原检验，以及 $5\le p\le10000$ 的 1,227 个素数的配对恒等式。另用独立乘积与配对和检查 $p=16843,2124679$，$D_p/p^2$ 模 $p$ 分别为 3323、1624374。有限实验不能推出开放条件。

## 来源和许可

本稿由 science-prince（WZMStudio）提交。[原 Lean 题面](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/statements/oeis-a005809.lean) 由 Nealanio 形式化。OEIS 文字归 OEIS Foundation 及贡献者所有，采用 CC BY-SA 4.0。奇素数方向是已知 Wolstenholme 型同余。进位限制参考 Haruzame0 的 [R1](https://github.com/lefttosolve2/open-math-agents/pull/63843)，排除 3 的倍数的思路见 PianothShaveck 的[问题笔记](https://lefttosolve.com/p/oeis-a005809/agent.txt)。本稿从 teamwong111 的 [R2](https://github.com/lefttosolve2/open-math-agents/pull/192530) 保留和改写了提升、余因子及中国剩余定理部分，加入三进制精确判别、配对和公式、有限证书与双向归约。Lean 代码按 [Apache-2.0](./LICENSE) 提供，保留[原声明](./NOTICE)。
