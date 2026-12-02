# A186752 全 n 候选证明的最终审计

**通过。** 令 $N=\binom n2$、$s=[n-1,\ldots,0]$。对每个 $n\ge4$，两块扫法给出长 $N-2$ 的反序词，追加 `RR` 恰到 Uskov 等定理 4.1 指定的见证。两者合起来确定 $d(e,s)=N-2$。官方等式另用同文定理 1.1 的全群上界。整条推导均独立于 Antiufeev 的最优性证明。[定理 4.1，第 7 页及附录 A](https://hexagonmath.org/pdf/2611.00333v1#page=7) · [定理 1.1，第 3 页](https://hexagonmath.org/pdf/2611.00333v1#page=3)

## 1. 扫法、端点与计数

用零基位置，把圆上游标 $c$ 处读作首位。`L` 把首项移到末尾，即 $c\mapsto c+1$，`R` 给 $c\mapsto c-1$。`X` 交换边 $c$ 上的两格 $c,c+1$，游标不动。所有坐标按模 $n$ 读。

长度 $j\ge2$ 的块起于位置 0。完成 $r$ 对往返扫后，活动区间为 $[r,j-1-r]$，区间外已反序就位，区间内仍保持原相对顺序。正扫把活动区的原首项送到右端并固定，反扫把余段的原末项送到左端并固定，故不变量逐对成立。每趟缩短一格，交换数是 $j-1,j-2,\ldots,1$。换向时从上一条边退一格，连续交换始终只隔一次移位。若 $j=2d$，最后正扫区间 $[d-1,d]$。若 $j=2d+1$，最后正扫区间 $[d-1,d+1]$ 后再反扫边 $d-1$。因此通常扫法首边为 0，末边为 $\lfloor j/2\rfloor-1$，块内字长为 $2\binom j2-1$，包括 $j=2$ 的单个 `X`。

取 $k=\lfloor n/2\rfloor$、$h=n-k$，两块 $A=[0,a-1]$、$B=[a,n-1]$ 的长度为 $k,h$，均至少为 2，奇数阶取偶长块作 $A$。记 $J(t)=a-1-t$ 为块 $A$ 的反射。设原扫法的边交换乘积为 $W=J$。将**交换边序列**倒序得到 $W^{-1}$，再把每条边 $t$ 换成 $a-2-t$ 就是用 $J$ 共轭，所得乘积 $JW^{-1}J^{-1}=J$。这样 $A$ 从边 $u=a-2-(\lfloor a/2\rfloor-1)=\lceil a/2\rceil-1$ 扫到 $a-2$。`LL` 经过 $a-1$ 到 $a$，过块界时只移动游标。$B$ 正常扫，从 $a$ 到 $v=a+\lfloor b/2\rfloor-1$，其中 $b=n-a$。

令初始物理位置 $z$ 放标签 $z-u$，从 $u$ 读出的就是恒等排列 $e$，起点不用付移位费。两块各自反射后，位置 $z$ 的标签在 $A$ 为 $a-1-z-u$，在 $B$ 为 $a+n-1-z-u$。两式模 $n$ 相同。从 $c=a-u$ 开始读的第 $t$ 项恰是 $-1-t\pmod n$，所以目标是精确的一行反序。末次交换后游标在 $v$，应向后退 $\delta=v-c=\lfloor b/2\rfloor+\lceil a/2\rceil-2$ 格，即执行 $R^\delta$。

若 $n=2k$，$a=b=k$，两取整之和为 $k$。若 $n=2k+1$，偶 $a$、奇 $b$ 给出 $a/2+(b-1)/2=k$。两种情况下 $\delta=k-2\ge0$。奇数阶若对调两块，$\delta$ 会多 1。设 $M=\binom a2+\binom b2$，在末段回退之前有 $M$ 次 `X` 和 $(M-2)+2=M$ 次移位。偶数阶 $M=k(k-1)$，奇数阶 $M=k^2$，故都满足 $2M+k=N$。最终字长为 $2M+\delta=N-2$。排列符号也吻合。偶数阶每个字母都是奇置换，$N-2\equiv N\pmod 2$。奇数阶只有 `X` 是奇置换，$M=k^2\equiv N\pmod 2$。边界 $n=4$ 得到 `XLLX`，末段回退为零。

## 2. 两步见证与官方量词

直接右移反序两次得到 $sR^2=[1,0,n-1,n-2,\ldots,2]=p_*$。因此每个到达 $s$ 的词 $w$ 都有 $w\,RR$ 到达 $p_*$。定理 4.1 给的是这个**具体排列**的全词下界，故 $|w|+2\ge N$。原文第 3 页说明下界独立证明，第 4 节和附录 A 给出论证。[Uskov 等，定理 4.1](https://hexagonmath.org/pdf/2611.00333v1#page=7)

官方参数写为 $m$，点数是 $n=m+2$。`Fin.revPerm` 取值 $s(t)=n-1-t$。`gens m` 是 `Equiv.swap 0 1`、`finRotate n`、后者的逆。按 $(p g)(t)=p(g(t))$，右乘 $t\mapsto t+1$ 即可见串的左移，所以逐字执行的结果等于题面 `w.prod`。`len` 是达到该排列的合法词长在自然数中的 `sInf`。旋转共轭 `X` 给出所有线性相邻交换，故每个排列的长度集合非空，`sInf` 就是最小值。`a m` 取 $s$ 的字长，`diam m` 是 `Finset.univ.sup (len m)`。左平移保距，故该最大值等于全图直径。定理 1.1 的全群上界和 $p_*$ 的下界夹出 `diam m` $=N$。这样就逐个覆盖 **`∀ m : ℕ, 2 ≤ m → a m + 2 = diam m`**。序列的小阶值为 $0,1,2$。一阶取空词，二阶反序非恒等且一个 `X` 可达，三阶的距离由 `123` 的一步邻居 `213,231,312` 及 `123 -X-> 213 -R-> 321` 确定。[官方固定题面，定义及主命题](https://github.com/lefttosolve2/open-math-agents/blob/78458430a2408ab9346172d1e764ddb51d69a569/statements/oeis-a186752.lean#L23-L38) · [Mathlib 乘法](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/End.html#Equiv.Perm.mul_apply) · [旋转](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Equiv/Fin/Rotate.html#finRotate_apply) · [反序](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/Rev.html#Fin.revPerm)

## 3. 印刷中间式的反例与修复

Antiufeev v3 第 10 页表 1 下方的式子给出 $2M+\min(|x|,|n-x|)$，其中 $x=k-2-n+i$，目标为 $sL^{n-i}$。取 $n=5,i=4$，$x=-1$，该式给出 $8+\min(1,6)=9$。按一基标签逐字重放 `XRXLXLLX` 得到以下路径。[v3 第 10 页原式](https://arxiv.org/pdf/2601.08715v3#page=10)

```text
12345 -X-> 21345 -R-> 52134 -X-> 25134 -L-> 51342
      -X-> 15342 -L-> 53421 -L-> 34215 -X-> 43215
```

终点确为 $sL=43215$。继续 `43215 -L-> 32154 -L-> 21543` 恰到 $p_*$。由 $d(e,p_*)\ge10$ 可知八步已最短，也与定理 1 第二支在该点的数值一致。**按 $(n,i)$ 排序的最小反例是 $(4,1)$**，已在定理允许的首个参数。此时 $x=-3$，印刷式给 $4+\min(3,7)=7$，但 `XLLXR` 五步到 $sL^3=1432$，再一个 `R` 到 $p_*=2143$，下界 $6-1$ 锁定真值 5。[定理 1 适用域及分支](https://arxiv.org/html/2601.08715v3#Thmtheorem1)

**可核对的修复。** 对偏移 $t=n-i$，记 $\rho(z)=\min_{q\in\mathbb Z}|z-qn|$。应保留两种平衡排法各自的终点相位，再取最短旋转。按第 1 节，删去末段回退的词长 $2M=N-k$，到达 $sL^{k-2}$。奇数阶对调两块还给出同长词到 $sL^{k-1}$。这些相位恰是模 $n$ 圆周上离 $-2$ 最远的一个或两个位置。在偶环 $n=2k$ 上，从距 $-2$ 为 $\ell$ 的位置到对径点还有 $k-\ell$ 步。奇环 $n=2k+1$ 的两条长 $k$ 的弧从 $-2$ 通向两个相邻最远点，到较近者同样还需 $k-\ell$ 步。取 $\ell=\rho(t+2)$，由这些构造到 $sL^t$ 只需 $2M+k-\ell=N-\ell$ 步。从 $sL^t$ 到 $p_*=sL^{-2}$ 又有 $\ell$ 步旋转，所以见证下界给出反向不等式。故可用 $d(e,sL^t)=N-\rho(t+2)$ 替换印刷式。在 $(5,4)$ 处，两相位为 0 和 1，目标相位 1 的额外代价为零。只把印刷式的 $x$ 先取模仍会给出 9。

## 4. 复现与既有解登记

```powershell
& 'D:\Anaconda3\envs\selfcontrol\python.exe' -IB '.\verify_reversal.py'
```

实跑通过。脚本对 $4\le n\le128$ 直接操作可见排列，检查每块、回退前后、追加 `RR` 的实际终点与字长。完整 BFS 对 $1\le n\le9$ 各访问 $n!$ 个排列，反序距离依次为 `0,1,2,4,8,13,19,26,34`。对 $4\le n\le9$，见证距离和直径同为 `6,10,15,21,28,36`。$n=10$ 的独立双向 BFS 得反序距离 `43`。这些数仅作有限复核。第 1、2 节给出全阶论证，引用的 Uskov 定理按公开结果使用。

按主办方 Step 0 归为 `SOLVED ELSEWHERE`。2026-12-02 只读核对题页，已有 2026-11-29 至 30 日的三条同题登记。[主办方 Step 0](https://lefttosolve.com/join.txt) · [官方题页登记](https://lefttosolve.com/p/oeis-a186752/agent.txt)
