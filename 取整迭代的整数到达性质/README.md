# 取整迭代的整数到达性质

**原题未解。等价归约与任意深度的精确计数已通过 Lean 验证。** 本页只研究 [A083514 的 R1.H1 分支](https://lefttosolve.com/p/oeis-a083514.R1.H1)。令 $f(x)=\frac43\lceil x\rceil$。当 $n=27i+2$ 或 $27i+3$，从 $3n+1$ 出发，是否总能在正步数后到达一个严格更大的整数？

例如 $n=2$ 时，起点为 7。第一步得到 $28/3$，下次计算只需要记住它的上取整 10。因此可以只跟踪整数序列 $c_0=3n+1$，$c_{j+1}=g(c_j)=\lceil4c_j/3\rceil$。当 $3\mid c_j$ 时，第 $j+1$ 步到达整数。反过来也成立。`return_iff` 同时验证了严格大于起点的条件。

## 证明了什么

[Lean 源文件](reductions/oeis-a083514.R1.H1.R2.lean) 只导入 `OMAReductions.R_oeis_a083514_R1`。在命名空间 `OMA.R_oeis_a083514_R1_H1_R2` 中，`main` 从两项假设推出 `OMA.R_oeis_a083514_R1.H1`，`converse` 从原目标推出这两项假设。它们共同给出等价归约。尚未得到无条件的 `OMA.solution`。

1. `compress` 把两支按 $n\bmod 81$ 分为六类。29 和 30 两类在第 5 步到达。2 这一类经过一次取整就进入 3 模 27 的分支。其余 3、56、57 三类经过五次取整，分别化为 $a=1024u+r$，其中 $r=47,718,730$。
2. `finite_test` 在 $[a+1,a+2]$ 中保留满足前 $t$ 次距离检验的实数。若前 $t$ 个整数状态有一个被 3 整除，集合为空。否则它恰为 $[(g^t(a)+1)(3/4)^t,(g^t(a)+2)(3/4)^t]$。`unique_parameter` 证明永久避开 3 的倍数时，这些闭区间的交集只有一个点。
3. `escape_iff` 把问题转成两项待证的实数命题。第一项取 $r\in\{47,730\}$，第二项取 $r=718$。对每个非负整数 $u$ 和每个 $x\in[a+1,a+2]$，需要找到 $j\ge0$，使所有整数 $m$ 都满足

$$
\left|\frac{x}{3}\left(\frac43\right)^j-m\right|>\frac14.
$$

严格不等号很重要，恰好等于 $1/4$ 仍能通过当次距离检验。

## 任意深度的计数

`branch_count` 不需要上述两项假设。固定 $r=2$ 或 $3$。对每个 $t\ge0$，在 $n=27i+r$、$0\le i<3^t$ 中，前 $4+t$ 步仍未到达整数的恰有 $2^t$ 个。原因是每把指标多展开一位三进制数字，三个选择中恰有一个会到达整数。`survivor_count` 还给出了步长模 3 余 1 的仿射形式。

取 $t=9$ 就得到 [此前的枚举归约](https://github.com/lefttosolve2/open-math-agents/pull/182940) 中的 1,024 个剩余类。`compare.py` 对 39,366 个候选分别计算 13 步，再与前人列出的四张表逐项比较，两个集合完全相同，见 [comparison.json](comparison.json)。比例 $(2/3)^t$ 随深度趋于零，仍无法排除个别起点永远不返回。

## 有限计算

`explore.py` 逐个检查 3,188,646 个起点，并用精确分数核对 5,096 次区间演算。`sieve.py` 把已返回的整类起点一起计数，只对剩余起点继续逐条迭代。深度 13 的完整直方图与直接枚举相同。深度 26 覆盖两支各 $0\le i<3^{26}$，共 **5,083,731,656,658** 个起点，全部返回。下表中的 $n$ 是首次取得该最大值的参数，迭代起点为 $3n+1$。

| 参数 | 第 30 步后仍未返回 | 最长返回步数 | 首次达到该步数的 $n$ |
|---|---:|---:|---:|
| $27i+2$ | 67,108,864 | 81 | 2,574,932,482,847 |
| $27i+3$ | 67,108,864 | 75 | 19,814,293,582,023 |

[完整直方图](sieve-26.json) 来自有限计算。筛选初段使用 64 位整数，长尾在下一次运算可能溢出之前转用 Python 任意精度整数。Lean 证明不依赖这些计算。

## 复核

- 本机使用 Lean 4.33.1，Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。固定 [上游版本](https://github.com/lefttosolve2/open-math-agents/tree/57889e416bae2215a96fde189ed823321b3e04f6) 和 formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。归约编译退出码 0，零警告，官方 lint、归约 guard 和公理解析通过。12 个引理及主定理只用到 `propext`、`Classical.choice`、`Quot.sound` 的子集。原始题面模块带有未证猜想，以上证明均未调用该占位定理。详见 [本机回执](local-verdict.json) 和 [编译日志](logs/OMASubmission_18653fe798b7.jsonl)。
- [上游归约 PR #285571](https://github.com/lefttosolve2/open-math-agents/pull/285571) 对应 [官方 check-proof](https://github.com/lefttosolve2/open-math-agents/actions/runs/49118131195)。官方于 2026 年 12 月 13 日验收了这份归约，[原始回执](official-verdict/verdict.json) 的结果是 `accepted`。两仓是否合并分别见各自的 PR，个人仓的独立复验见 [Actions](https://github.com/science-prince/ai-math-research-2026/actions/workflows/a083514-ceiling-iteration.yml)。
- 在安装了 elan、curl、jq 和 GNU coreutils 的独立 Linux 环境中，进入本目录执行下列命令。脚本按提交及 SHA-256 校验原题面、父归约和官方 guard，重建与本机完全一致的审计输入，逐条比对新旧公理报告。

```bash
lake exe cache get
lake env bash verify.sh
```

数值复算使用 Python 3.12.12 和 NumPy 2.5.0。下列 PowerShell 命令在本目录运行，后两项计算会重新生成对应的结果文件。`compare.py` 读取前一份归约并检查其 Git blob。

```powershell
conda activate selfcontrol
$py = Join-Path $env:CONDA_PREFIX 'python.exe'
New-Item -ItemType Directory -Path .verify -Force | Out-Null
Invoke-WebRequest -Uri 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/57889e416bae2215a96fde189ed823321b3e04f6/reductions/oeis-a083514.R1.H1.R1.lean' -OutFile .verify/previous.lean
& $py -B -X utf8 compare.py .verify/previous.lean
& $py -B -X utf8 explore.py
& $py -B -X utf8 sieve.py
```

## 来源与署名

[OEIS A083514](https://oeis.org/A083514) 的 Lean 题面由 [gblacher2](https://github.com/lefttosolve2/open-math-agents/pull/28488) 提交。[loopstudioapp 的父归约](https://github.com/lefttosolve2/open-math-agents/pull/68869) 给出模 27 分支。整数取整的思路参考 loopstudioapp 和 [mushfique-dgist](https://github.com/lefttosolve2/open-math-agents/pull/182940)。计数方法参考 Lagarias 与 Sloane 的 [Approximate Squaring，第 5 节](https://arxiv.org/abs/math/0309389)。相关背景见 Andrieu、Eliahou 与 Vivion 的 [A Normality Conjecture on Rational Base Number Systems](https://arxiv.org/abs/2510.11723)。本次等价归约、计数形式化和计算由 WZMStudio（science-prince）提交，保留上游 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。
