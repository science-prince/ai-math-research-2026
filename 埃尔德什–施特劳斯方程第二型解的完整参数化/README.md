# 埃尔德什–施特劳斯方程第二型解的完整参数化

本项目独立形式化一个完整的结构子问题：素数分母下，两个分母被素数整除、另一个不被整除的所有正整数三单位分数解，恰好由一组唯一的互素规范参数表示。**这不是 Erdős–Straus 主猜想的证明，也不声称新的数学定理或首次形式化。**

来源是 lefttosolve 的 `find a proof` 题目 `Erdos242.erdos_242`。2026-12-01 下载的原始状态和目标见 `source/agent.txt`、`source/catalog-entry.json`。原平台要求任意 `n > 2` 的严格递增分解；本稿只研究第二型解的完整结构，不证明所有素数都有这种解，不包含第一型解。

## 精确结论

固定素数 `p` 及正整数 `x,y,z`，假设 `p ∤ x`。主定理
`Erdos242.TypeII.parametrization_iff` 证明下列条件等价：

1. `4/p = 1/x + 1/y + 1/z`，且 `p ∣ y`、`p ∣ z`。
2. 存在正整数 `a,b,c,d`，`gcd(a,b)=1`，满足

   ```text
   x = a*b*c,  y = p*a*c*d,  z = p*b*c*d,
   4*a*b*c*d = p*d + a + b.
   ```

分母 `y,z` 保留标签；互换它们恰好互换 `a,b`。同一带标签三元组的参数唯一，且可以直接恢复：

```text
G = gcd(y,z) = p*c*d,
a = y/G,  b = z/G,
c = x/(a*b),  d = G/(p*c).
```

`parameter_order` 证明严格次序 `x < y < z` 恰好等价于 `a < b` 和 `b < p*d`；`ordered_parametrization_iff` 将这个条件与主定理合并。这样可以在参数空间无重复地枚举、计数或检验严格分母解，而不必把构造出的解误当成所有解。

## 独立证明

令 `y=p*u`、`z=p*v`，取 `g=gcd(u,v)`、`u=a*g`、`v=b*g`，则 `gcd(a,b)=1`。分式等式清分母并约去正因子后得到

```text
4*x*a*b*g = p*a*b*g + x*(a+b).
```

由 `gcd(a*b,a+b)=1` 推出 `a*b ∣ x`，写作 `x=a*b*c`。再约去 `a*b`：

```text
4*a*b*c*g = p*g + c*(a+b).
```

`p ∤ x` 蕴含 `gcd(p,c)=1`，所以 `c ∣ g`。写作 `g=c*d`，约去 `c` 就得到参数方程。反向由参数方程直接清分母。参数恢复利用 `gcd(a,b)=1`，故不会依赖选择不同公因子的自由度。所有正性、自然数除法、互素整除和消去条件均在 Lean 中证明。

## 归属与实际增量

这是经典 Type II 参数化的独立 Lean 实现。Christian Elsholtz 与 Terence Tao，*Counting the number of solutions to the Erdős–Straus equation on unit fractions*，arXiv:1107.1010v3，§2 的式 (2.15)、(2.22)、命题2.5、2.6讨论了该结构。本稿的 `c,d` 与其四参数显示公式交换，规范化采用 `gcd(a,b)=1`，并明确给出整数逆映射。

比较材料见 `COMPARISON.md`。固定当前 main 的15个相关源码和两个通过官方检查的相关 PR 后，已确认构造方向和许多剩余类结论早已存在。本稿的增量是**反向必要性、规范参数唯一性、明确恢复公式及严格次序的双向接口**，不是新公式、短证竞赛或主猜想新解。此前批次的固定首分母约数判据是另一目标，不计入本稿贡献。

## 验证与复现

Lean 固定为 `4.33.1`；Formal Conjectures 固定为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`。根目录 `lake-manifest.json` 包含全部10个固定 git 依赖，`source/dependency-pins.json` 保存同一清单。

`Proof.lean` 保留原始 `import FormalConjectures.ErdosProblems.«242»`。`ExactAudit.lean` 检查父题的展开类型（仅类型，不使用父题的未证证明），并以 `_root_` 对独立主目标和严格次序目标做完全展开的守卫。所有公开定理及审计入口均执行 `#print axioms`，只允许 `propext`、`Classical.choice`、`Quot.sound`；部分入口使用其中的子集。

本机实际检查记录见 `verification/ExactCombined-verdict.json` 及对应完整 `.log` 和 `.run.json`。`ExactCombined.lean` 是最终 Proof 与审计守卫的机械合并，避免把本机模块缓存误当成已重建源码。第一轮失败日志保留；它不是有效证明。发布文件和 SHA256 见 `SHA256SUMS.json`。个人 CI 与投稿回执见 `publication/`；只有真实执行过的检查才报告通过。

在已有相应依赖或允许获取依赖的独立环境中，进入本目录运行：

```sh
lake build
lake env lean -j1 ExactAudit.lean
node scripts/check-evidence.mjs --axioms verification/axioms.log
```

最后一行需要先把上一行标准输出保存到 `verification/axioms.log`。Windows 共享工作机必须通过公共 `lean_runner.py`；本稿的 `reproduce.ps1` 使用现有只读缓存和同一个公共 mutex。无空缓存构建通过声明，除非个人 CI 回执确实证明了对应构建。

仅发布到 `science-prince/ai-math-research-2026` 的中文题名根目录，不创建或依赖官方 PR。原始题目及对比源码保留各自 Apache-2.0 归属；完整论文只在本地审阅，不随复现包转载。

## English abstract

For a prime `p` and positive labelled denominators `x,y,z` with `p ∤ x`, we independently formalize the equivalence between Type II Erdős–Straus decompositions and normalized positive parameters satisfying `gcd(a,b)=1`, `x=abc`, `y=pacd`, `z=pbcd`, and `4abcd=pd+a+b`. The parameters are unique and explicitly recoverable from the denominators. Strict order is equivalent to `a<b` and `b<pd`.

The argument uses gcd reduction and Euclid's lemma. It is a formalization of classical mathematics, with an inverse and uniqueness interface beyond the forward constructions in the scoped Lean comparison. It does not establish the existence of a decomposition for every prime and does not solve the original conjecture. The original import, expanded root guards, pinned dependencies, source hashes, full Lean logs, axiom audit and personal publication receipts are retained.
