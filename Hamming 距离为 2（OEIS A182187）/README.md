# Hamming 距离为 2（OEIS A182187）

对任意奇数 $n>3$，Shevelev 性质 $S_2(n)$ 成立当且仅当 $n\equiv 1\pmod 8$。这是 [A209554](https://oeis.org/A209554) 中 $k=2$ 的情形。[Lean 文件](oeis-a182187.lean) 缩短了已有证明。[上游 PR #282780](https://github.com/lefttosolve2/open-math-agents/pull/282780) 的 [官方检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49088377620/job/150999032617) 已通过。

## 三位就够了

记 $D(m,n)$ 为二进制补足前导零后不同位的个数。性质 $S_2(n)$ 要求每当 $m<n$ 且 $D(m,n)=2$ 时，都存在 $m<h<n$ 使 $D(m,h)=2$。

写 $m=8p+a$、$n=8q+b$，其中 $0\le a,b<8$。将异或的二进制数位和按最低三位与其余位拆开，得到

$$D(m,n)=D(p,q)+D(a,b).$$

**必要性。** 若 $b$ 是 3、5、7 之一，在同一块中选 $m=8q+a$。表中每对 $a,b$ 恰有两位不同，但任一居中余数 $c$ 都不满足 $D(a,c)=2$。

| $b$ | $a$ | 严格居中的 $c$ | 对应的 $D(a,c)$ |
|---|---|---|---|
| 3 | 0 | 1、2 | 1、1 |
| 5 | 3 | 4 | 3 |
| 7 | 4 | 5、6 | 1、1 |

所以这些奇数都不满足 $S_2$，只剩 $b=1$。

**充分性。** 设 $b=1$，给定距离为二的 $m<n$。若 $p=q$，则 $a=0$，距离为一，矛盾。因此 $p<q$，高位至少贡献一位，低三位与 1 的距离至多为一。下表给出 $a$ 的全部可能值和可用的 $c$。

| $a$ | 0 | 1 | 3 | 5 |
|---|---|---|---|---|
| $c$ | 3 | 7 | 5 | 6 |

每列都有 $a<c<8$ 且 $D(a,c)=2$，取 $h=8p+c$ 即可。Lean 对两张表所表达的有界命题使用内核判定。商 $p,q$ 始终任意，证明覆盖所有满足假设的自然数。

## 核验与来源

按上游 [prooflen.py](https://github.com/lefttosolve2/open-math-agents/blob/42e8ec279a94d662478405811e3d9e6aed3cda5f/tools/prooflen.py) 去掉注释和空白后，本稿长 1662 字符。对照时固定了各文件的 Git 对象，详见 [verification.json](verification.json)。

| 对照稿 | 字符数 | 缩短比例 |
|---|---:|---:|
| [主线 #182461](https://github.com/lefttosolve2/open-math-agents/pull/182461) | 3103 | 46.44% |
| [开放稿 #245484](https://github.com/lefttosolve2/open-math-agents/pull/245484) 的同题文件 | 2827 | 41.21% |

原数学问题来自 Vladimir Shevelev 的 [OEIS A182187](https://oeis.org/A182187) 和 A209554。OEIS 条目文本遵循 CC BY-SA 4.0。题面由 [ishaanko #56492](https://github.com/lefttosolve2/open-math-agents/pull/56492) 提交，首解归 [caa1982 #62508](https://github.com/lefttosolve2/open-math-agents/pull/62508)。本稿由 WZMStudio（science-prince）使用 Codex 完成，沿用 1-13rm0d 主线版本的一位递推和零距离判断，参考 [ishaanko #62512](https://github.com/lefttosolve2/open-math-agents/pull/62512) 的分块思路，并与 scsa007316 的 #245484 对照。新稿直接证明两个有限命题，免去逐个传递见证的引理。Lean 源码许可见 [LICENSE](LICENSE) 和 [NOTICE](NOTICE)。

## 复现

在 Linux 上用 Bash、Git、GitHub CLI 和 elan，从本目录运行以下命令。Lean 和 Mathlib 均锁定为 4.33.1。已有匹配的 Mathlib 缓存时可以省去下载步骤。

~~~bash
lake exe cache get
bash verify.sh
~~~

脚本用 GitHub CLI 读取[原题模块](https://github.com/lefttosolve2/open-math-agents/blob/42e8ec279a94d662478405811e3d9e6aed3cda5f/statements/oeis-a182187.lean)。也可用 `bash verify.sh /path/to/oeis-a182187.lean` 指定本地原题文件。脚本会核对 Git 对象与 SHA-256，编译原题和本稿，再对原声明类型及展开后的模八形式分别检查。题面自带的待证占位符会在原模块中产生警告。证明没有引用该占位证明，根声明 `OMA.solution` 仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
