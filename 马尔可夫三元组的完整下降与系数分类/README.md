# 马尔可夫三元组的完整下降与系数分类

本项独立形式化了三元 Markov–Hurwitz 方程的经典下降与完整生成定理。对任意正整数系数和正整数坐标，

\[
x^2+y^2+z^2=kxyz,
\]

所有解恰好由两个初始解 `(k,x,y,z)=(3,1,1,1)`、`(1,3,3,3)` 经坐标置换与 Vieta 变换 `z ↦ kxy-z` 有限次生成。因此存在正整数解当且仅当 `k=1` 或 `k=3`。

这是已知数学的独立 Lean 形式化及对已核对 `k=3` 下降形式化的系数推广，不是新数学定理，也不是马尔可夫数唯一性猜想的解决；不主张首个形式化或最短证明。唯一研究目标为 `MarkovHurwitz.generation_iff`，系数分类和平台定义桥接是该目标的推论与接口。未拆分为多项计数。

## 来源与作用

- Left to Solve 来源：<https://lefttosolve.com/p/wp-uniqueness-conjecture-for-markov-numbers>，读取时属于 **find a proof**，原目录来源为 Wikipedia list (not formalized)。实际实时 agent brief 已提供正式声明，不能由旧目录的空声明推断它尚未形式化。
- 原猜想：两个满足 `0<a≤b≤c`、`a²+b²+c²=3abc` 的三元组若最大坐标相同，则两较小坐标相同。原命名空间、原导入和精确声明保存在 `OMAStatements/S_wp_uniqueness_conjecture_for_markov_numbers.lean`；声明作者 @Tchikrazi。
- 本成果给出可递归遍历全部三元组的完备性基础。`ExactAudit.lean` 中 `normalized_generation` 与原始 `IsNormalizedMarkovTriple` 直接双向对应，确保对象没有偷换。
- 生成完备性不意味着不同生成路径有不同最大坐标；本稿不证明唯一性主猜想、R1.H1、R1.H2 或 R1.H3。

## 精确目标

`Proof.lean` 使用整数 `ℤ` 并显式要求四个量均为正。

```lean
theorem generation_iff {k x y z : ℤ} :
    Solution k x y z ↔ Generated k x y z

theorem coefficient_classification (k : ℤ) :
    (∃ x y z, Solution k x y z) ↔ k = 1 ∨ k = 3
```

`Generated` 是只含两个初始解、交换、循环置换、Vieta 变换的归纳谓词；其构造子没有把解方程本身作为假设。因此反向结论不是定义复述。`generated_sound` 对任意生成步骤证明正性和方程保持，`solution_generated` 证明每个解都可生成。

## 数学证明

将坐标排列为 `0<x≤y≤z`，令 `d=kxy-z`。方程给出 `zd=x²+y²>0`，故 `d>0`，并且 Vieta 变换保持方程。由 `(y-z)²+x²=(kx-2)yz>0` 得 `kx≥3`。于是

\[
f(y)=x^2+(2-kx)y^2\le x^2-y^2\le0,
\quad f(t)=t^2-kxyt+x^2+y^2=(t-z)(t-d).
\]

若 `y<z`，因 `f(y)≤0` 必有 `d≤y<z`。将 `(x,y,d)` 重新排列，坐标和严格减小。若 `y=z`，由 `kx≥3`、`x≤y` 与原方程，得到 `x=y=z` 和 `kx=3`，只剩两初始解。对正坐标和的自然数值作强归纳即得完备性，逆向利用 Vieta 变换的对合性恢复原解。整数性用于 `kx≥3` 和 `kx=3` 的因子分类，不能删去。

## 比较与归属

见 `COMPARISON.md`。已保存当前 upstream main `14b7c849dae93e60ba1dda429d57581add9321ff` 的原声明和 R1，以及相关 PR #163861、#163921 的精确 head 源码。它们已有 `k=3` 的下降、树生成及更强的特殊唯一性成果；本稿不把这些思想或结论冒认为新贡献。新增覆盖是统一的任意正整数系数方程、全部解的两个轨道生成、系数可解性分类，且对原平台谓词完成精确桥接。相关稿件的真实验证与限制见比较记录。

## 复现

固定 Lean `4.33.1` 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。本题根目录 `lake-manifest.json` 包含 Mathlib 及全部传递依赖的精确 pin，与 `lakefile.toml` 一致。仅需 Mathlib；不依赖完整 formal-conjectures 库或其他代理成果。

通用独立工程：

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
node scripts/check-evidence.mjs --pins
lake env lean -j1 -DmaxHeartbeats=1000000 ExactAudit.lean > verification/axioms.log
node scripts/check-evidence.mjs --axioms verification/axioms.log
```

原工作区 Windows 核验：使用 `D:/Anaconda3/envs/selfcontrol/python.exe -X utf8 -B verify_local.py`。脚本通过原工作区公共 `lean_runner.py` 取得 `Local\AI4MATHSmallProblemsLeanCompiler` 锁；共享依赖只读，输出全部写本目录。此脚本的路径约定只适用于原批次目录；其他机器使用上面的 Lake 命令。

`verification/local-exact-verdict.json` 将七个公开入口、输入 SHA256 与真实 Lean 输出绑定。原平台声明文件保留其尚未证明的占位；本稿证明和审计文件不含占位，七个入口的传递公理必须都限于 `propext`、`Classical.choice`、`Quot.sound`。`original_target_type_guard` 仅检查原定理的**类型**，既不调用也不证明原猜想。

没有宣称本机执行过空缓存安装。个人 CI 以真实 Actions 回执为准；官方 PR/CI 按用户要求不提交、不依赖。

## 文件与许可

- `Proof.lean`：独立生成与下降证明。
- `ExactAudit.lean`：展开根目标、原类型守卫、精确谓词桥接和七项公理审计。
- `source/`：来源、候选、main/PR 源码、作者及状态快照。
- `verification/`：本地真实日志、公理输出和摘要回执。
- `LICENSE` 与 `NOTICE`：Apache-2.0 和逐文件归属。源目录的网页摘要保持来源标记。

English statement and limitations: [README.en.md](README.en.md).
