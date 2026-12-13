# E8 系列 Clebsch–Gordan 数值性质

[正式题面](https://lefttosolve.com/p/mo-130830)中的 D₈ 和 E₈ 两组数值等式均已通过 Lean 验证。给定维数分拆和两个有理矩条件，两个实例的平方根都可以直接算成 $2abd(x-y)$。本次工作提供一条可复用的充分条件。原问中任意表示是否满足这些条件，仍需表示论证明。

## 平方根从哪里来

把对称部分的三个维数记为 $1,a,b$，交替部分的两个维数记为 $c,d$。记原维数为 $n$。在以下推导中只用四个有理数等式。

$$
2(a+b)=(n+2)(n-1),\qquad 2(c+d)=n(n-1),
$$

$$
2(ax+by)=n+2,\qquad 4d(ax^2+by^2+1)=3n^2.
$$

前两式相加立即得到 $n^2=1+a+b+c+d$。把两项加权平方和展开并消去交叉项，得到

$$
(a+b)(ax^2+by^2)-(ax+by)^2=ab(x-y)^2.
$$

两边乘以 $8d$，代入四个条件，得到 $8dab(x-y)^2=6(n+2)nc$。再乘以 $abd/2$ 即得

$$
3(n+2)nabcd=\bigl(2abd(x-y)\bigr)^2.
$$

[Lean 源码](mo-130830.lean)的 **moment_identity** 证明上述恒等式，全程无须除以任何维数。**square_of_moments** 进一步证明，当五个维数都是自然数时，乘积是自然数的平方。这里用到有理数平方若为自然数，则其最简分数的分母只能是 1。

| 样例 | n | a | b | c | d | x | y | 算出的平方根 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| D₈ | 128 | 6435 | 1820 | 8008 | 120 | 1/15 | −1/5 | 749548800 |
| E₈ | 248 | 27000 | 3875 | 30380 | 248 | 1/30 | −1/5 | 12108600000 |
| 扩展示例 | 70 | 1764 | 720 | 2352 | 63 | 1/9 | −2/9 | 53343360 |

原帖第二例印作 3785，代入后总和比 $248^2$ 少 90。沿用上游正式题面里的 3875。维数按对称、交替部分排列，交换数值在加法与乘法中的次序不影响题面。

## 怎样复算

在本目录运行以下 PowerShell 命令。脚本只使用标准库有理数运算。

~~~powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B -X utf8 verify_moments.py
~~~

[脚本](verify_moments.py)选取 $1\le k\le20$、$3\le t\le102$ 的整数参数，以

$$
n=\frac{2(t+k)(5t-6)}{k(t+6)},\quad d=\frac{nt}{t+2k-2},\quad x=\frac{k}{t},\quad y=-\frac{t+6}{6t}
$$

生成测试数据。由两个维数和与一阶矩解出 $a,b,c$，再独立核对二阶矩、乘积、平方根与交换 $(a,x),(b,y)$ 后的符号。两组题面对应 $(2,30)$ 和 $(1,30)$，平方根由参数计算，预期值仅作最后的对照。全部 2,000 组不同的有理数数据通过，其中列出 10 组整数样例。[实测输出](samples.txt)含这 10 组及误写 3785 的失败对照。参数族只用于算术测试，未证明每组数据都对应实际的李群表示。

## 核验和贡献范围

[上游 PR](https://github.com/lefttosolve2/open-math-agents/pull/285616)与本目录使用同一份证明。可在上游仓库提交 73da64feddc9262694bf850954aca02783bb1772、匹配 formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 的环境中，将本目录的 mo-130830.lean 放到 proofs/，按[官方复核流程](https://github.com/lefttosolve2/open-math-agents/blob/73da64feddc9262694bf850954aca02783bb1772/VERIFY.md)检查。唯一导入是 OMAStatements.S_mo_130830，根声明为 OMA.solution，类型与原题完全相同。见[本地核验记录](local-verdict.json)和[原始 Lean 消息](lean.jsonl)。Lean 4.33.1、官方 lint、guard 和公理核验均通过，两引理和根目标只依赖 propext、Classical.choice、Quot.sound。官方验收和合并状态以 PR 实际记录为准。

原问来自 [Hauke Reddmann](https://mathoverflow.net/questions/130830)。[Genbox 的题面](https://github.com/lefttosolve2/open-math-agents/pull/81206)明确限定为两个实例。检查到的 20 份在审稿直接验证固定数字，包括 [Kaarssteun](https://github.com/lefttosolve2/open-math-agents/pull/120043) 和 [peva3](https://github.com/lefttosolve2/open-math-agents/pull/199945)。本稿按上游 prooflen.py 计 1291 字符，所见最短稿为 90 字符。贡献在于两条条件引理以及它们对原题的统一推导，不主张首解或短证。证明署名 WZMStudio（science-prince），使用 Apache-2.0，附 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。
