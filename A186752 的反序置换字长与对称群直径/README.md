# A186752 的反序置换字长与对称群直径

对每个 $n\ge4$，从恒等排列变为反序排列所需的最少步数是 $\binom n2-2$。同样的操作作用于全体排列时，直径是 $\binom n2$。两者相差恰好两步，这就证明了 OEIS A186752 与 A186783 的关系。以下推导使用 Uskov 等人于 2026 年 11 月 12 日公开的直径定理及其指定的最远排列。[Uskov 等，定理 1.1，PDF 第 3 页](https://hexagonmath.org/pdf/2611.00333v1#page=3)

## 证明

记 $N=\binom n2$，$e=[1,2,\ldots,n]$，$s=[n,n-1,\ldots,1]$。允许的三个单位代价操作是左移一位 $L$、右移一位 $R$、交换最前面两个元素 $X$。记最少步数为 $d$。

**下界。** 定理 1.1 给出 $d(e,p_*)=N$，其中 $p_*=[2,1,n,n-1,\ldots,3]$。从 $s$ 连做两次 $R$ 就得到 $p_*$。因此到达 $s$ 的任意操作序列追加两步都能到达 $p_*$，故 $d(e,s)\ge N-2$。这里用到了定理给出的具体最远排列。[原论文，定理 1.1](https://hexagonmath.org/pdf/2611.00333v1#page=3)

**上界。** 将位置固定在一个圆周上，用游标表示当前可见行的首位。$L$ 让游标前进一步，$R$ 让它后退一步，$X$ 交换游标处和下一处的标签。置 $h=\lfloor n/2\rfloor$，把圆周分成相邻的两段，长度 $a,b$ 取自 $\{h,n-h\}$，且 $a+b=n$。若 $n$ 为奇数，让 $a$ 为其中的偶数。两段都至少有两格。

长度为 $j$ 的直线段可用交替扫描反转。沿内部边从左往右依次交换，把原首项送到最右端。固定该端，再从右往左把原末项送到最左端。继续交替固定一端，每一趟分别交换 $j-1,j-2,\ldots,1$ 次。把边按左端点从零编号，第一次交换位于边 $0$，最后一次位于边 $\lfloor j/2\rfloor-1$，相邻两次交换之间游标恰移一步。

在第一段 $[0,a-1]$，将该扫描的边序列倒序并镜像。所得序列仍反转该段，起于 $u=\lceil a/2\rceil-1$，终于边 $a-2$。执行两次 $L$ 到边 $a$，再用原扫法反转第二段 $[a,n-1]$，终于 $v=a+\lfloor b/2\rfloor-1$。若 $M=\binom a2+\binom b2$，至此用了 $M$ 次交换，两段内部共 $M-2$ 次移位，段间两次移位，合计 $2M$ 步。

为检查最终朝向，将标签暂改为 $0,\ldots,n-1$。初始游标在 $u$，于是物理位置 $z$ 的初始标签为 $z-u\pmod n$，读出的行仍是恒等排列。两段各自反转后，位置 $z$ 的标签为 $a-1-z-u\pmod n$。第一段反射常数是 $a-1$，第二段是 $a+n-1$，所以两式同余。从位置 $a-u$ 开始读即得到 $n-1,\ldots,0$。将游标由 $v$ 退至此处，恰需 $\lfloor b/2\rfloor+\lceil a/2\rceil-2=h-2$ 次 $R$。因此总长为 $2M+h-2=N-2$。由 $a+b=n$ 且 $a,b$ 相差至多一，$2M+h=N$ 可由 $n=2h$ 和 $n=2h+1$ 分别代入。此构造也适用于 $n=4$，给出的四步是 `XLLX`。[逐步构造与边界](AUDIT_REVERSAL.md)

这就得到 $d(e,s)=N-2$。定理 1.1 还给出整个 Cayley 图的直径为 $N$，两者相减即得命题。该证明使用直径定理及上面的显式词，避开了反序文献中有误的中间化简。[Uskov 等，原文](https://hexagonmath.org/2611.00333v1)

## 文献与官方声明的对照

Antiufeev 定理 1 也陈述了反序的精确值。在其记号中取 $i=n$，即 $sr^{n-i}=s$。令 $k=\lceil n/2\rceil$，因 $n-k=h\ge2$，第三个分支给出 $d(e,s)=k(k-1)+h(h-1)-2+h=N-2$。在 $n=4$ 处两个分支都给附加项 $2$。v3 第 10 页表 1 后的中间化简式在 $n=5,i=4$ 时给出 $9$，而 `XRXLXLLX`把 `12345` 经过八步变为 `43215`。再左移两次到达最远排列 `21543`，故实际距离为 $8$。这个反例定位的是中间式。[定理 1](https://arxiv.org/html/2601.08715v3#Thmtheorem1) · [原式第 10 页](https://arxiv.org/pdf/2601.08715v3#page=10)

官方参数是 $m$，排列点数是 $n=m+2$。把零起始编号 $j$ 改为 $j+1$ 后，`Fin.revPerm` 就是 $s$，`Equiv.swap 0 1` 就是 $X$，两种旋转对应 `finRotate` 与它的逆。合法词的长度集合就是从 $e$ 到所指定排列的路径长度集合。用各个旋转共轭 $X$ 可得到所有线性相邻换位，所以这个集合非空，`len` 的自然数下确界就是最短路长。平移保持 Cayley 图的距离，故 `Finset.univ.sup (len m)` 等于图直径。由 $m\ge2\iff n\ge4$ 即得官方结论 `a m + 2 = diam m`。[官方声明的固定版本](https://github.com/lefttosolve2/open-math-agents/blob/78458430a2408ab9346172d1e764ddb51d69a569/statements/oeis-a186752.lean)

个人仓库归档的是这项既有结果的数学核验。公开 Lean 工程对应全群直径定理，Left to Solve 的 PR #65760 合入 A186752 的题面。本次官方领题返回 `queue_full`。题目简报已保留三条 `SOLVED ELSEWHERE` 登记。[公开 Lean 工程](https://github.com/PalomarArchive/snow-ghost--lrx-lean--49af8803720c) · [官方题面 PR](https://github.com/lefttosolve2/open-math-agents/pull/65760) · [题目简报](https://lefttosolve.com/p/oeis-a186752/agent.txt) · [Step 0 规则](https://lefttosolve.com/join.txt)

直接复现可在此目录运行 `python -I -B verify_reversal.py`。脚本检查两种平衡分块的方向与端点，并对低阶排列进行穷举。完整证明、文献错误的两个显式反例和执行记录见 [最终审计](AUDIT_FINAL.md) · [直径源码核验](AUDIT_DIAMETER.md) · [验证脚本](verify_reversal.py) · [本次执行输出](verification/LOCAL_VERIFICATION.json)。
