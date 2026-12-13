# 平方与平方加素数的表示

**原题未解。已通过 Lean 验证的是下述三项估计推出原题的归约。**

[OEIS A020495](https://oeis.org/A020495) 记录既非平方数、又无法写成平方数与素数之和的自然数。例如 10 依次减去 0、1、4、9，得到 10、9、6、1，没有一个是素数。Hardy 与 Littlewood 的猜想 H 预言这样的数只有有限多个，还预言每个大非平方数有多少种表示。这里区分平方项和素数项，允许平方项取 0。

[官方题面](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/statements/oeis-a020495.lean) 由 [@Dugongue](https://github.com/lefttosolve2/open-math-agents/pull/15188) 形式化。归约作者为 WZMStudio（@science-prince），使用 Codex / GPT-6。[上游归约提交](https://github.com/lefttosolve2/open-math-agents/pull/286098) 的审核、合并与本仓独立 CI 分别记录在各自的 GitHub 页面。

## 本次贡献

[Lean 源码](reductions/oeis-a020495.R1.lean) 保留原导入，主声明在命名空间 `OMA.R_oeis_a020495_R1` 中。

```lean
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a020495.main
```

原题的计数记为 $r(n)$。记 $P(n,m)$ 为对所有 $2<p≤m$ 的素数按大小截断的乘积，因子为 $1-χ_n(p)/(p-1)$，其中 $χ_n(p)$ 是雅可比符号。三个输入都只使用有限和或有限积，极限仍需证明。

| 待证估计 | 需要控制的量 | 在归约中的作用 |
| --- | --- | --- |
| H1 | 对非平方数 $n$，所有 $m≥n$ 上，$n<p≤m$ 且 $p>n\sqrt{\log n}$ 的素数和 $\sum χ_n(p)/p$ 一致趋于 0 | 建立每个固定非平方数的乘积收敛及对角截断的相对误差 |
| H2 | 主弧和除以 $D_n=\sqrt n P(n,n)/\log n$ 后趋于 1 | 给出主项 |
| H3 | 其余频率的和除以同一 $D_n$ 后趋于 0 | 排除足以抵消主项的波动 |

三者是充分条件。推导不假设三者从猜想 H 反向成立。尤其是只对几乎所有 $n$ 成立的平均估计，仍可能漏掉无限多个例外。

### 为什么可以只考虑有限乘积

对任意自然数 $n$ 和 $2≤a≤m$，`log_error` 证明

$$
|\log P(n,m)-\log P(n,a)+\sum_{a<p\le m}\chi_n(p)/p| \le \frac{2}{a-1}-\frac{2}{m-1}.
$$

求和限于素数。把 $χ_n(p)$ 的三种取值分别代入对数的上下界，单项误差至多 $2/(p-2)-2/(p-1)$。在所有整数上求和即可相消。此界无需任何未证假设。

`near_window` 无条件处理 $n<p≤n\sqrt{\log n}$。令 $X=n\sqrt{\log n}$，将每项的绝对值放大到 $1/n$。由 Mathlib 的切比雪夫上界，总量最终至多 $(\log 4+1)/\sqrt{\log n}$，对分子和截断点都一致。

加上 H1，得到 $m≥n$ 时对数差一致趋于零。还要从大输入下的估计回到每个固定的小非平方数 $d$。奇素数上乘以 4 不改变雅可比符号，故每个 $P(4^k d,m)=P(d,m)$，且 $4^k d$ 仍非平方。选足够大的 $k$，便可用 $4^k d$ 作柯西准则的起点。取指数得到正的极限 $S(d)$，并证明 $P(n,n)/S(n)→1$。这里始终按素数大小依次截断。

### 为什么两部分频率合计恰好是表示数

令 $L=2n+1$，对每个频率 $a$ 把

$$
\frac{1}{L}\cos\left(\frac{2\pi a(k^2+p-n)}{L}\right)
$$

在 $0≤k≤⌊√n⌋$、素数 $p≤n$ 上相加。再对模 $L$ 的全部频率求和，正交性只保留 $k^2+p≡n$ 的项。由于 $k^2+p≤2n<L$，保留下来的恰好是整数等式。这个计数恒等式包括 $k=0$ 和 $n=0$，不依赖 H1 至 H3。

取 $B=⌊n^{1/8}⌋$。若存在 $1≤q≤B$，使 $qa$ 到 $L$ 的最近倍数距离至多 $B$，就把该频率放入主弧。剩余频率全部放入次弧。H2 与 H3 相加后得到 $r(n)/D_n→1$，因此充分大的非平方数都至少有一种表示。最后乘上 $P(n,n)/S(n)$ 就得到原题的渐近式。

### 主弧还可以化简到哪一步

[主弧上平方和的统一替换](MAJOR.md) 给出一项单独的纸笔推导。把平方指数和换成完整高斯和与积分的乘积，整个主弧的误差至多 $3(1+π)B^3$，相对于 $D_n$ 趋于 0。这部分未作 Lean 形式化。[数值检查](major_model.py) 用 NumPy、SciPy 复核了 [524 个输入和 2,810 个格点](major.json)。

## 复核

- 固定 Lean 4.33.1 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。核验时从上游固定提交下载原题面和官方 guard，分别检查 SHA-256。题面的占位仅用于指定类型，全部 18 条引理和归约主定理的公理记录见 [local-verdict.json](local-verdict.json)。归约 SHA-256 为 `d51bc3e41e4298ca6e6488a3ff4911aeee1a3fe18fd45b5ea1eb78c537db8cc1`。
- Linux 环境在本目录运行 `lake exe cache get`，然后运行 `lake env bash verify.sh`。脚本核对源文件、根声明、官方 guard 及逐条公理输出。工作流只对本题目录和本题工作流本身的变动触发。
- 数值旁证可在含 NumPy 的 Python 环境运行 `experiment.py`。此处由 Anaconda 的 selfcontrol 环境运行，记录在 [experiments.json](experiments.json)。精确整数计数复现了 0 至 1,000,000 的 21 个例外。2,057 组傅里叶浮点交叉检查最大绝对误差约 $1.42×10^{-14}$。另核查 955,533 个对数误差界和 1,050,621 个符号缩放等式。不同平台的末位浮点数可有差异。这些有限检查不验证任何无穷极限。

## 来源与许可

数学问题见 Hardy 和 Littlewood 的 [原始论文](https://doi.org/10.1007/BF02403921) 以及 [OEIS A020495 条目及其参考文献](https://oeis.org/A020495)。序列数据来自 OEIS Foundation，按 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) 署名。Lean 代码沿用上游 Apache-2.0，见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。
