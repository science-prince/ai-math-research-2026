# 五圈任意分部的精确二色分割代价

本项独立形式化一个与 Erdős 23 极值构造直接相关的完整优化命题。设五个循环分部的大小为非负实数 `a,b,c,d,e`，一种颜色在各部占有 `u,v,w,x,y`，并满足相应的闭区间约束。定义

```text
C = uv+(a-u)(b-v) + vw+(b-v)(c-w) + wx+(c-w)(d-x)
  + xy+(d-x)(e-y) + yu+(e-y)(a-u).
```

本项证明 `min C = min(ab,bc,cd,de,ea)`，同时给出下界和达到下界的端点见证。零大小分部允许出现。对于自然数分部大小，`natural_attainment` 给出自然数分割见证，因此实数松弛没有间隙。

## 精确目标与贡献范围

- 唯一目标：`Erdos23.WeightedC5.minimum_monochromatic_cost`。
- 原始导入：`FormalConjectures.ErdosProblems.«23»`。
- 来源池：Left to Solve 的 `find a proof`，父题 `Erdos23.erdos_23`。2026-12-01 读取的 API 快照 `source/site-parent.json` 为 `kind=open`、`category=research open`、`solution=null`。
- 贡献性质：经典初等事实的独立 Lean 形式化，以及任意分部、允许零部、实数分割与整数达到证书的统一接口。未声称新数学、全局首证或短证纪录。
- 这不是平台已有注册步骤的补全，也没有证明原 Erdős 23 猜想。

五圈膨胀图的相邻两部之间是完全二部图。若第一种颜色的顶点数分别为 `u,v`，则该对分部的单色边数是 `uv+(a-u)(b-v)`；这说明该代价公式的图论用途。删除所有单色边得到二分图。本交付的 Lean 核验范围是上面的完整代价优化和整数见证；没有另行形式化一般有限图的边集基数与该公式之间的桥接定理，不能把它冒充原 `blowupC5_tight` 或父猜想的 Lean 解。

## 独立证明

`independent-argument.md` 在读取已有证明正文前记录了思路。代价对每个分割变量分别仿射。`interval_lower` 用

```text
a f(u) = (a-u) f(0) + u f(a)
```

证明区间内的下界由两个端点控制，并单独处理 `a=0`。连续应用五次，得到 32 个端点情形。端点对应每部整体着同一种颜色，奇圈上至少有一条单色边，其代价不少于最小相邻部乘积。其余单色边代价非负。选定最小权边后沿剩余路径交替着色，恰好达到该最小值。

`cost_lower` 形式化任意共同下界；`leastWeight_le_cost` 取五个乘积的最小值；`endpoint_attainment` 明确列出五种达到见证；最终定理同时组合下界与达到性。

## 与既有工作的必要比较

比较锚点为上游 main `cfb6e33b203475461ba3c707ff15868ed7733bba`。`source/current-main-erdos23-proofs.json` 保存当时 19 个相关源文件的 Git blob；本地同 pin 镜像的匹配和补充回读记录保存在 `source/`。

上游 `Erdos23.blowupC5_tight.lean` 的等大分部图论下界早已存在，采用边不交五圈的计数证书。原贡献来自上游作者，相关历史稿保留了 `@steveDOTdigital` 的署名。个人仓库也已有该等大目标的短证，不能重复计作本项贡献。

相关 PR #138702 与 #102391 继续缩短同一等大目标。读取时两者均 open，正文自述验证不等于本次独立验证；其中 #102391 自述的是 Lean 4.36.0。本项不依赖它们，也不比较不等价目标的代码长度。上游 n5 的加权有限分部步骤还使用固定顶点总数、额外顶点或图结构假设，其适用范围与本项自由五分部的精确最小值不同。检索记录仅支持这次限定范围的比较，不支持穷尽文献或首创声明。

## 检查与复现

依赖固定为 Lean `4.33.1`，Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`。根目录 `lake-manifest.json` 与 `lakefile.toml` 一致，并完整记录传递依赖。

`ExactAudit.lean` 使用原父题的 `type_of% @_root_...` 做定义相等的类型守卫，只读取其类型；独立目标另用全部展开的代数公式及 `_root_` 名字核验。导入依赖保留的开放题占位证明不会作为本证明使用；传递公理审计负责检验这一点。

本机检查通过公共 `Local\AI4MATHSmallProblemsLeanCompiler` mutex 串行执行，原导入的编译产物只写在本题目录。`verify-local.ps1` 的路径适用于原 Windows 工作站，必须使用 Anaconda 的 `selfcontrol` Python。原模块的首次调用因 PowerShell 参数转义退出，失败日志保留，不算证明失败或成功。

独立环境复现：安装指定 Lean 工具链后，在本目录运行 `lake update`（若需要获取已锁定依赖）、`lake exe cache get`，然后 `bash verify.sh`。脚本先核对源码 SHA256，再构建 `Proof`，检查完整目标并审计全部七个声明的传递公理，仅允许 `propext`、`Classical.choice`、`Quot.sound`。共享工作站不可绕开 mutex 执行这些重型命令。

2026-12-01 的最终本机判定为 **accepted**：原模块、修正后候选、精确审计分别 exit 0；七项打印均只有允许的三公理。见 `verification/local-exact-verdict.json`。首轮候选的两个写法错误和端点算术超时，连同完整失败稿 `verification/attempt-01.lean` 与日志均保留；它不属于 Lake 构建目标。CI 是否执行和结果以发布回执为准，不以这段复现说明代替运行证据。

## Attribution and license

New proof: WZMStudio, with Codex (GPT-6), independently written for this task. Apache-2.0; see `LICENSE` and `NOTICE`. Formal Conjectures statement snapshot is retained unchanged with its copyright header. Comparison sources and PR text remain attributed to their original authors. No upstream PR is requested or submitted under the user's personal-only publication instruction.

## English summary

For arbitrary nonnegative part sizes of a five-cycle blow-up, the monochromatic-edge cost of a two-color split has exact minimum `min(ab,bc,cd,de,ea)`. The proof moves each split variable to an endpoint using separate affinity, checks the odd-cycle endpoint configurations, and constructs an attaining cut. Natural part sizes admit natural attaining splits, so the real relaxation has no integrality gap.

This is an independent formalization of classical mathematics, not a solution of the general Erdős 23 conjecture and not a claim to have replaced its registered Lean targets. The fully checked interface is the algebraic cost optimization; the finite-graph cardinality bridge is explained mathematically but not separately formalized. Existing equal-part graph proofs and their authors are explicitly acknowledged. No unrelated or stronger baseline is used to claim a shorter proof.
