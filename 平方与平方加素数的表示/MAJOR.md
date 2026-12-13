# 主弧上平方和的统一替换

本页给出 H2 的一个无条件化简。以下为纸笔推导，未包含在 Lean 核验范围内。它只处理平方项，素数项仍需估计。

沿用 Lean 文件中的 $L=2n+1$、$B=\lfloor n^{1/8}\rfloor$，取 $n\ge 1$。记 $e(t)=\exp(2\pi i t)$，写成

$$
T(\alpha)=\sum_{p\le n}e(\alpha p),\qquad
Q(\alpha)=\sum_{0\le k\le\sqrt n} e(\alpha k^2).
$$

第一项只对素数求和。在每个主弧格点 $\alpha=a/L$，选取满足 $1\le q\le B$、$|qa-hL|\le B$ 的一对整数 $q,h$，若有多解就取字典序最小的一对。每个格点只计一次。写 $\beta=\alpha-h/q$，定义

$$
G(h,q)=q^{-1}\sum_{r=0}^{q-1} e(hr^2/q),\qquad
I(\beta)=\int_0^{\sqrt n} e(\beta t^2)\,dt.
$$

**结论。** 把主弧表达式

$$
M(n)=\frac1L\operatorname{Re}\sum_{a\text{ 主弧}}e(-n\alpha)T(\alpha)Q(\alpha)
$$

中的 $Q(\alpha)$ 换成 $G(h,q)I(\beta)$，所得 $M_0(n)$ 满足

$$
|M(n)-M_0(n)|\le 3(1+\pi)B^3.
$$

## 每个格点

令 $A(t)=\sum_{0\le k\le t} e(hk^2/q)$。序列以 $q$ 为周期。写 $t=jq+v$，其中 $0\le v<q$。前 $jq$ 项贡献 $jqG$，剩余 $\lfloor v\rfloor+1$ 项的模至多 $q$，且 $|vG|\le q$。所以 $|A(t)-tG|\le 2q$，此处包含 $k=0$。

对 $f(t)=e(\beta t^2)$ 用分部求和，再对 $G\int f$ 分部积分，两式相减得

$$
Q-GI=(A(\sqrt n)-\sqrt n G)f(\sqrt n)-\int_0^{\sqrt n}(A(t)-tG)f'(t)\,dt.
$$

由于 $|f'(t)|=4\pi |\beta|t$，误差至多 $2q(1+2\pi |\beta|n)$。代入 $q|\beta|\le B/L$ 和 $2n<L$ 得 $2(1+\pi)B$。

## 全部格点

固定 $q$，设 $g=\gcd(q,L)$。模 $L$ 的乘 $q$ 映射的像是 $g$ 的倍数，每个像有 $g$ 个原像。绝对值至多 $B$ 的候选余数中，至多 $2\lfloor B/g\rfloor+1$ 个是 $g$ 的倍数，故该分母至多贡献 $2B+g\le 3B$ 个格点。求并集得主弧格点数至多 $3B^2$。再用 $|T(\alpha)|\le n<L/2$ 即得结论。全过程无需分母互素假设。

## 归一化后误差仍消失

对奇素数 $p$，局部因子满足

$$
\log(1-\chi_n(p)/(p-1))\ge\log(1-1/(p-1))\ge-1/(p-2)\ge-3/p.
$$

第二步用 $1-u^{-1}\le\log u$。取 $C=\log 4+1$，切比雪夫上界给出充分大 $x$ 上 $\pi(x)\le Cx/\log x$。分部求和得到

$$
\sum_{p\le n}\frac1p =\frac{\pi(n)}n+\int_2^n\frac{\pi(t)}{t^2}\,dt
\le C\log\log n+O(1).
$$

故 $P(n,n)\gg (\log n)^{-3C}$，常数与 $n$ 无关。相对于 $D_n=\sqrt n P(n,n)/\log n$，误差为 $O(n^{-1/8}(\log n)^{1+3C})=o(1)$。因此 H2 等价于 $M_0(n)/D_n\to1$，仍需处理主弧上按有理点振荡的素数和。这里没有推断 H1 或 H3。

## 有限检查

在 Anaconda 的 selfcontrol 环境运行 major_model.py 可复核 major.json。程序独立用两种方法构造主弧并要求集合一致。另用 SciPy 的 Fresnel 积分计算 $I$。共测 524 个输入、2,810 个主弧格点，包含 $B$ 改变的阈值，最大聚合绝对误差约为 0.41348。有限浮点结果仅检查实现与推导是否相符。
