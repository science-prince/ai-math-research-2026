# Collatz 两奇数节点周期的完整分类

本题独立形式化了一个已知的初等周期障碍：正整数 `m,n,a,b` 满足

\[
3m+1=2^a n,\qquad 3n+1=2^b m
\]

当且仅当 `(m,n,a,b)=(1,1,2,2)`。主声明是
`CollatzConjecture.TwoOddCycle.classification`，完整源码为 [Proof.lean](Proof.lean)。
它没有奇性、互异性、排序或数值上界等额外前提。

这不是 Collatz 主猜想的新解，也不主张数学新颖性或首次形式化。
这是只负责一个精确目标的一次独立证明；没有把辅助引理分开计数。

## 与原题的关系

父题来自 Left to Solve 的 [Collatz conjecture](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)，
2026-12-01 实时 API 显示 `kind=open`，页面池为 `find a proof`，`solution=null`。
父题要求每个正整数的 `collatzStep` 轨道最终到达 1。
保留的原始导入是 `FormalConjectures.Wikipedia.CollatzConjecture`；
原目标快照在 [source/original-parent.lean](source/original-parent.lean)。

在通常的奇数到奇数加速表述中，从 `m` 到 `n` 的一段轨道满足
`3*m+1=2^a*n`，其中 `a>0` 是连续除二次数。因此恰有两个奇数节点的
循环必满足本题的两个方程；结论迫使两个节点都等于 1，从而排除非平凡循环。
一个奇数节点的情形可重复该节点两次。这里只形式化了这个完整的代数分类，
没有另行形式化“任意轨道的奇数节点计数”与两个方程之间的编码定理。

三或更多奇数节点的周期、无界轨道，以及主猜想的全称收敛性均未由本稿解决。

## 证明

交换两个方程后设 `m≤n`。若 `m≥2`，则 `a≥2` 会给出
`4n≤3m+1≤3n+1`，矛盾，所以 `a=1`，即 `2n=3m+1`。
再分 `b≤2` 与 `b≥3`：前者给出 `3n+1≤4m`，后者给出 `8m≤3n+1`。
两种情形分别与 `2n=3m+1`、`m≥2` 矛盾，因此 `m=1`。

现在 `2^a*n=4`。如果 `a=1`，则 `n=2` 且第二个方程要求 `2^b=7`，
被 `b≤2` / `b≥3` 排除。否则 `a≥2`，所以 `n≤1`，结合正性得到 `n=1`。
最后 `2^a=2^b=4` 给出 `a=b=2`。反向直接代入。

首次独立论证在读取相关证明正文前保存于
[independent-argument.md](independent-argument.md)。所有量词均无搜索截断。

## 贡献与比较

实质贡献是一个仅用自然数算术、二幂单调性及有限分支的直接分类接口；
不依赖有限下降计算证书、奇偶字编码、对数估计或未解决的周期假设。
完整比较见 [COMPARISON.md](COMPARISON.md)。

当前上游 main 的更一般周期路线能覆盖更大范围，本稿不声称胜过其结论强度。
所核对范围内没有找到这个精确四变量充要条件的现成声明。
因此本稿是已知结果的独立直接形式化，不报告“缩短百分比”，
不把那些更强路线的额外分支算成本题基线。

## 验证与复现

- Lean `4.33.1`；Formal Conjectures 固定为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- 本机共享 mutex `Local\AI4MATHSmallProblemsLeanCompiler` 下真实运行；原始导入和展开的根目标通过。
- `#print axioms` 只报告 `propext`、`Classical.choice`、`Quot.sound`。
- [verification/local-exact-verdict.json](verification/local-exact-verdict.json) 与
  [verification/draft-01.log](verification/draft-01.log) 保存接受回执和真实输出。
- 原文件中的父猜想含未证明占位；本稿只使用其定义与导入，公理审计证实未依赖父猜想证明。
- 没有 `sorry`、`sorryAx`、新增公理或 `native_decide`。`by decide` 仅核验常数 `0<2`。
- 两项非阻断 linter 提示是缺少模块文档格式及私有辅助引理的未显式使用参数。

初次 Python 包装脚本在内核接受后打印 Unicode 日志发生 GBK 编码错误；
已修复为 UTF-8，并以同源 SHA256 复用真实接受回执，脚本返回 0，没有重复排队编译同稿。

标准联网环境（需 Git、Lean/Elan、Node.js；不会使用 Python）：

```sh
lake exe cache get
lake build .lake/packages/formal_conjectures/FormalConjectures/Wikipedia/CollatzConjecture.lean
bash verify.sh
```

仓库本题根目录的 `lake-manifest.json` 与 `lakefile.toml` 同时提交；
manifest 来自同 pin 的已用依赖锁，逐项核对全部 10 个依赖，不仅在 source 下保存快照。
本机未重复下载依赖；上面的干净环境流程由专属个人仓库 CI 执行，
CI 状态以真实 GitHub 回执为准，本机接受不等同于 CI 成功。

原 Windows 主机的共享缓存复现入口（所有重型 Lean 都经公共 runner）：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -B ./verify_local.py --label recheck
```

共享缓存只读；父模块需要编译时，产物写入本题 `verification/fc-oleans/`。
源码摘要见 [proof.sha256](proof.sha256)，发布源码应与该摘要和本机回执完全一致。

## English summary

For positive natural numbers `m,n,a,b`, the equations
`3*m+1=2^a*n` and `3*n+1=2^b*m` hold exactly when
`(m,n,a,b)=(1,1,2,2)`. This complete algebraic classification rules out
nontrivial accelerated Collatz cycles with two odd nodes, independently of
finite descent certificates. The Lean statement does not require an oddness
assumption. The connection to arbitrary orbit encodings is explained above,
not claimed as an additional machine-checked bridge theorem.

This is an independent formalization of known mathematics, with no novelty
or first-formalization claim. The Collatz conjecture remains outside the scope
of this result. Only the standard three Lean axioms are used. Upstream main
and related PR comparisons are explicitly bounded; no inflated shorter-proof
percentage is claimed. Publication is to the personal research repository only.

## 归属与许可

本证明由 WZMStudio / GitHub `science-prince` 的管理员4第012位代理独立撰写，
Apache-2.0，见 [LICENSE](LICENSE)。上游父题、比较快照和对应来源保持原作者归属，
详见 [NOTICE.md](NOTICE.md)。不创建官方 PR，`official_status=not_required_per_user`。
