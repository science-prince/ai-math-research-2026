# 特殊部分和序列中素数的无限性

**原题未解。** 已通过 Lean 验证的内容包括 15 条无条件引理和一条以 H1 和 H2 为前提的归约。其中一条无条件定理证明，对任意固定自然数 $L$，都有无穷多项的最小素因子大于 $L$。筛掉所有小于固定界的素因子后，仍可能留下合数。

[Left to Solve 题面](https://lefttosolve.com/p/oeis-a174989) · [条件归约 PR #285728](https://github.com/lefttosolve2/open-math-agents/pull/285728) · [OEIS A174989](https://oeis.org/A174989)

## 问题与贡献

记 $b(i)$ 为把 $i$ 的所有因子 2 去掉后，加 1 再除以 2 的结果，$a(n)=\sum_{i=1}^n b(i)$。例如 $a(1),\ldots,a(9)$ 为 $1,2,4,5,8,10,14,15,20$。Griffin N. Macris 猜想有无穷多个下标 $n\ge 1$ 使 $a(n)$ 为素数。原题由 [@unserus](https://github.com/lefttosolve2/open-math-agents/pull/19432) 在 Lean 中陈述。

### 从整数反查下标

沿用 Macris 的奇偶递推，把 $n$ 在二进制下逐次右移。若 $n<2^h$，令 $u_j=\lfloor n/2^j\rfloor$，则有

$$6a(n)=n^2+3n+\sum_{j=0}^{h-1}(u_j\bmod 2)(u_j+1).$$

对正下标，归纳得到 $n^2+3n+2\le 6a(n)\le n^2+5n$。因此给定正整数 $m$，若 $m=a(n)$，唯一候选下标为

$$n=\left\lfloor\frac{\lfloor\sqrt{24m+1}\rfloor-3}{2}\right\rfloor.$$

再用上面的二进制和检验即可。例如 $m=20$ 时还原出 $n=9$。同样的方法对 $m=19$ 给出 $n=9$，代回后不相等，排除了这个候选。

### 精确筛法归约

取 $k\ge 1$、$t=2^k$、$X=t^3$，只考察 $X\le n<2X$。此时 $t^2\le a(n)<t^6$。记 $S_k$ 为最小素因子至少为 $t^2$ 的项数，$P_k$ 为素数项数。每个筛剩的合数都恰有两个素因子，重数计入。令 $D_k$ 为满足 $t^2\le p\le q<t^4$ 且 $pq$ 通过上述下标及二进制检验的素数对数量，平方只计一次。Lean 中的 `split_count` 构造了双射并证明 $S_k=P_k+D_k$。

| 待证的估计 | 要求 | 涉及对象 |
| --- | --- | --- |
| H1 | 对任意 $B$，存在 $k>B$ 使 $4k S_k\ge X$ | 筛剩项的下界 |
| H2 | 对所有充分大的 $k$，有 $5k D_k\le X$ | 双素数变量与二进制和的上界 |

如果两条成立，就在任意远的某些区间上有 $20kP_k\ge X$。形式化主定理为 `OMA.R_oeis_a174989_R1.main : H1 → H2 → type_of% @OMA.S_oeis_a174989.main`。H1 和 H2 都是显式前提，目前都没有证明。

### 固定筛界下的无条件结论

在 `special_value` 中，先对 $s$ 归纳。取 $x=2^s$、$n=12x-3$，可得

$$a(n)=24x^2-3x-1,\qquad 4a(n)+1=(4x-1)(24x+3).$$

对任意正整数 $M=2^e m$，其中 $m$ 为奇数，令 $s+2$ 为 $\varphi(m)$ 的任意充分大的倍数。由欧拉定理 $4x\equiv 1\pmod m$，故 $4a(n)+1\equiv 0\pmod m$。又因 $s\ge 1$ 时 $a(n)$ 为奇数，得到 $\gcd(a(n),M)=1$。下标可以任意大。取 $M=L!$，就得到 `infinitely_many_rough`。

这里的 $L$ 必须先固定。H1 的筛界是随 $X$ 增长的 $X^{2/3}$，还要求控制留下的项数。上述构造没有给出这样的密度估计。

## 有限复算

`finite.py` 用奇数部分直接求和，复核每项的二进制公式和下标反演，并用试除法统计分解。前五块另外扫描 16,935,068 对候选素数，并逐一比对通过检验的素数对。共检查 299,592 个下标，区间之间有空隙。第 3 块包含一个素数平方。原始计数见 `counts.json`。

| $k$ | $X$ | $S_k$ | $P_k$ | $D_k$ | $4k S_k-X$ | $X-5kD_k$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 8 | 3 | 3 | 0 | 4 | 8 |
| 2 | 64 | 8 | 7 | 1 | 0 | 54 |
| 3 | 512 | 77 | 54 | 23 | 412 | 167 |
| 4 | 4096 | 404 | 253 | 151 | 2368 | 1076 |
| 5 | 32768 | 2585 | 1602 | 983 | 18932 | 8193 |
| 6 | 262144 | 18615 | 11394 | 7221 | 184616 | 45514 |

## 核验与来源

- [上游归约文件](https://github.com/lefttosolve2/open-math-agents/blob/d67e78ca962d50c66406d381ee5787df5136b5ec/reductions/oeis-a174989.R1.lean) 与本目录 `reductions/oeis-a174989.R1.lean` 逐字节相同。其中也包含固定界筛法的证明。
- 本地使用 Lean 4.33.1、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。上游 `lint.py`、原 import、根命名空间类型校验、`#oma_guard reduction` 和公理检查均通过。16 条定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。[上游检查 49125688807](https://github.com/lefttosolve2/open-math-agents/actions/runs/49125688807) 已给出 `accepted`，类型为 `reduction`。仅条件归约获验收。合并状态见 PR 页面。
- `verification/local-verdict.json` 对应核验工具基线 `09a0e70`，与提交所依据的 [75fdddd](https://github.com/lefttosolve2/open-math-agents/tree/75fdddd41954a6a56f0435bb98f3950a2d11dee1) 共核对 17 个 Git 对象，均一致。记录见 `verification/upstream-blobs.json`。原题模块按固定版本获取并校验 SHA-256。上游题面中的占位声明只用作类型来源。
- 在本目录使用 Bash、Node.js 和 GNU coreutils，运行 `bash verify.sh --recorded` 可离线重建完整审计输入并核对日志。要重新编译，在 Linux 下准备固定版本的 Lean、Mathlib 及缓存，运行 `lake exe cache get` 后执行 `lake env bash verify.sh`。可在命令末尾传入本地原题面路径。CI 用稀疏检出获取固定提交的题面，脚本核对 SHA-256 后才编译。有限计数可用 Python 3.9 或更新版运行 `finite.py` 复算，只用标准库。
- 归约与补充证明署名 WZMStudio（@science-prince）。OEIS 题源及元数据归 OEIS Foundation 和相应贡献者所有，适用 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)。上游 [题面](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/statements/oeis-a174989.lean) 和 [guard](https://github.com/lefttosolve2/open-math-agents/blob/75fdddd41954a6a56f0435bb98f3950a2d11dee1/tools/oma_guard.lean) 来自 Left to Solve，保留 `LICENSE` 与 `NOTICE`。本目录的证明和核验代码按 Apache-2.0 发布。
