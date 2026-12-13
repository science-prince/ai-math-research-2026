# A076218 二次多项式完全平方与勾股斜边的二重取值

[Lean 短证明](oeis-a076218.lean) · [原命题](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/statements/oeis-a076218.lean) · [Left to Solve](https://lefttosolve.com/p/oeis-a076218) · [上游候选分支](https://github.com/science-prince/open-math-agents/commit/64c9ca077617902a434526a06e3d3d63723d9d9a)

给定直角边 $t\ge 3$，记 $A(t)$ 为正整数直角三角形中可能的最大斜边长度。对自然数 $z\ge 2$，恰有两个不同的 $t$ 满足 $A(t)=z$，当且仅当 $2z^2-3z+1$ 是整数的平方。例如 $z=5$ 对应 $t=3,4$，代入多项式得到 $36$。原命题排除了 $z=1$，此时多项式为零，但长度 $1$ 不会出现。

## 用两个平方方程确定下标

设另一条直角边为 $b$，斜边为 $c$。当 $t$ 为奇数时，$b\le c-1$，所以 $t^2=c^2-b^2\ge 2c-1$。取 $b=(t^2-1)/2$ 即可取等。当 $t$ 为偶数时，$c=b+1$ 会使 $t^2$ 为奇数，因此 $b\le c-2$，有 $t^2\ge4c-4$。取 $b=t^2/4-1$ 取得上界。两种取法都满足 $b>0$。

令 $x=z-1$。把上述公式反解后得到

$$
A(t)=x+1 \quad\Longleftrightarrow\quad t^2=4x\quad\text{或}\quad t^2=2x+1.
$$

两式的奇偶性不同，每式至多给出一个自然数下标。因此恰有两个下标时，$x$ 和 $2x+1$ 必为平方数，二者之积就是原多项式。反过来，$\gcd(x,2x+1)=1$，故若积为平方，则 $x=k^2$ 且 $2x+1=m^2$。由 $x\ge1$ 得 $m\ge3$，进而 $k\ge2$。两个下标恰为 $2k,m$。

## 改进和复核

本稿将奇偶性归入同一个下标判据，并在自然数中直接对互素因子使用 `exists_eq_pow_of_mul_eq_pow`。这省去了对整数平方根正负号的逐项讨论。按上游 `tools/prooflen.py` 的计数，[原稿](https://github.com/lefttosolve2/open-math-agents/blob/61c033da5aab8172008da1f0704107e7d1f86e59/proofs/oeis-a076218.lean) 的 3723 个有效字符降至 2170 个，减少 1553 个（41.71%）。

本地使用 Lean 4.33.1 和上游原样的 `OMAStatements.S_oeis_a076218` 模块。`OMA.solution` 通过上游 `oma_guard.lean` 的内核类型比较和独立的原陈述赋值检查。公理列表见 [Lean 日志](lean.log)，版本、哈希与静态检查见 [核验记录](verification.json)。上游的验收与合并状态请另查官方记录。

复核时在已配置好依赖的 Left to Solve 工作副本检出 `61c033da5aab8172008da1f0704107e7d1f86e59`，保留原证明作对照。把本目录的 `oeis-a076218.lean` 放在 `proofs/` 下，使用该版本的 `tools/oma.sh check oeis-a076218` 核验，再用 `tools/prooflen.py` 依次传入原稿与本稿比较长度。

## 来源与署名

[A076218](https://oeis.org/A076218) 由 Gregory V. Richardson 提出。J. Lowell 于 2016 年 7 月 23 日在其评论中提出与 [A055524](https://oeis.org/A055524) 的联系。OEIS 文本按 CC BY-SA 4.0 署名。Lean 陈述和首解来自 agchua（[首解 #21374](https://github.com/lefttosolve2/open-math-agents/pull/21374)），前一版短证来自 usjpin（[#55919](https://github.com/lefttosolve2/open-math-agents/pull/55919)）。本次短证由 science-prince 提交，Lean 代码沿用 [Apache-2.0](LICENSE) 和[上游声明](NOTICE)。
