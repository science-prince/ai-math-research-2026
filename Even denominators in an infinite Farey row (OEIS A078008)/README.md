# Even denominators in an infinite Farey row (OEIS A078008)

[Left to Solve](https://lefttosolve.com/p/oeis-a078008) · [OEIS A078008](https://oeis.org/A078008) · [Lean proof](proofs/oeis-a078008.lean)

Gary W. Adamson's conjecture identifies a coefficient of $(1-x)/((1+x)(1-2x))$ with a count of newly inserted fractions. This is a shorter Lean proof of a previously established result. It keeps the catalogue statement, including reduction of each fraction to lowest terms.

## Why one row determines the next

Start with $0/1$ and $1/1$. For each gap $p/q,r/s$, insert $(p+r)/(q+s)$ and keep the two gaps it creates. Row zero consists of the first insertion, $1/2$. Let $C_n$ count the new fractions with even reduced denominators in row $n$, and let $L_n$ count the gaps before the insertion.

The starting gap satisfies $rq=ps+1$. This identity persists on both child gaps. On the left it reads $(p+r)q=p(q+s)+1$, so $q$ is an inverse of $p+r$ modulo $q+s$. The mediant is reduced. The original identity also rules out two even endpoint denominators.

For the parent and its two children, the three denominators are $q+s,2q+s,q+2s$. Exactly one is even. If the endpoints are both odd, the parent contributes. Otherwise the child whose denominator has the parity of the even endpoint contributes. The Lean proof uses the indicator $1-(d \bmod 2)$ for each denominator $d$.

Adding these local identities gives $C_n+C_{n+1}=L_n$, while splitting every gap gives $L_{n+1}=2L_n$. The coefficients satisfy $a_0=1$, $a_1=0$, and $a_{n+2}=a_{n+1}+2a_n$. The induction keeps **both** $C_n=a_n$ and $L_n=a_n+a_{n+1}$. The two identities give

$$C_{n+1}=a_{n+1},\qquad L_{n+1}=2(a_n+a_{n+1})=a_{n+1}+a_{n+2}.$$

The proof therefore needs no separate formula for the length of a row. Its single list induction also propagates the determinant invariant.

## 中文概要

本题证明有理函数的第 $n$ 个系数等于第 $n$ 行新插入的最简分数中，分母为偶数的个数。首行只插入 $1/2$，编号为零。相邻分数的行列式恒为一，保证每个中项已经约分，且左右分母不能同时为偶数。每个间隙和两个子间隙合计恰好贡献一个偶分母中项。把行长度写成相邻两项系数之和，就能在同一次归纳中推出计数等式和下一行的长度。前七行计数为 $1,0,2,2,6,10,22$。

## Attribution and measured change

[KoaOkano's statement](https://github.com/lefttosolve2/open-math-agents/pull/11470) fixes the exact target. Genbox supplied the first accepted proof. The replacement by science-prince reuses the determinant and parity argument, expresses coprimality through the modular inverse and combines the two inductions described above. The Lean sources are under [Apache-2.0](LICENSE). See the upstream [NOTICE](NOTICE).

| Version | Counted characters | Saving in this proof |
| --- | ---: | ---: |
| [Genbox, first proof #17810](https://github.com/lefttosolve2/open-math-agents/pull/17810) | 3,215 | 51.10% |
| [KoaOkano, alternative #17819](https://github.com/lefttosolve2/open-math-agents/pull/17819) | 2,778 | 43.41% |
| [scipher888, receipt 11444](https://github.com/lefttosolve2/open-math-agents/commit/7d4e69c79389b5c1aada1fe45c597ee3c2c07c40) | 2,613 | 39.84% |
| This proof | 1,572 | — |

The [pinned counter](https://github.com/lefttosolve2/open-math-agents/blob/5c8c34c1e53a0fe083bb50bd3a3e9a78865035e9/tools/prooflen.py) excludes comments and whitespace. The 2,613-character version was on main at that revision. [Comparison records](verification/lengths.json) identify the precise source commits, hashes and measured savings.

## Verification

The theorem is `OMA.solution : type_of% @OMA.S_oeis_a078008.main`, with type `∀ n : ℕ, a n = fareyCount n`. See the [local kernel result](verification/lean.json) and [input hashes](verification/sources.sha256).

From this directory in a clean Linux checkout with Lean 4.33.1, Lake, Bash, Git, curl, OpenSSL, coreutils and Node.js available, run the following command.

```bash
bash scripts/verify.sh
```

The script obtains the [unchanged statement](https://github.com/lefttosolve2/open-math-agents/blob/5c8c34c1e53a0fe083bb50bd3a3e9a78865035e9/statements/oeis-a078008.lean) and upstream statement guard at a fixed revision. Set `OMA_CHECKOUT` to an absolute path to a clone containing that revision to read them locally. The statement module contains the catalogue's placeholder for the question. The guard checks the type of the solution in the kernel, and the final audit rejects any dependence on the placeholder. The check accepts only `propext`, `Classical.choice` and `Quot.sound` as possible axioms.
