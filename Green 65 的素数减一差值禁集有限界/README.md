# Green 65 的素数减一差值禁集有限界

已在 Lean 4.33.1 中独立证明：若有限集合 A⊆{0,…,N−1} 的任意正差都不是某个素数减一，则

    |A| ≤ 2⌈N/7⌉，因此 7|A| ≤ 2N+12。

同一结论也对 A⊆{1,…,N}⊂ℤ 成立。任意七个连续位置中最多可选两个，局部例子 {0,3} 达到此界。

证明只需要素数 2、3、7：排除差 1、2、6。三个不同元素若处于长度 7 的区间，相邻间距至少 3，故其极差必为 6，产生矛盾。将区间按商 x/7 分组，每组至多两个，再求和。整数版本由 x↦(x−1).toNat 的单射归约。

这是与 Green 65 的 prime-minus-one 变体有关的初等有限辅助界，属于独立形式化；没有数学首创、首次形式化、完整主定理证明或既有证明缩短的主张。原变体要求幂次密度阈值 N^(1−c)，常数密度界 2/7 不能推出它。上游原文件注明该变体已由 Green 的论文解决；本题只完成所登记的有限辅助目标。

验证使用唯一一轮公共 mutex 核验，exit=0。原 import 为 `FormalConjectures.GreensOpenProblems.«65»`，固定 formal-conjectures 提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。展开的父根类型与自然数、整数独立目标均有 `_root_` 守卫；七个定理的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。没有使用未证明的父定理值。日志只有缺少模块文档注释的样式警告，编译及公理审计成功。

Proof.lean 的 SHA256：`88661ab7ee7166d19b4c1455db9d9350592cdac6e49ce7ffc47a69781c7f90b2`。源码通过后保持冻结；没有重复 Lean 编译。

复现文件：Proof.lean、Guard.lean、原文件快照 references/65.lean、依赖锁、verification/local-exact-verdict.json、完整 Lean 与公共 runner 日志。Windows 现场可在项目上下文运行 `D:/Anaconda3/envs/selfcontrol/python.exe -X utf8 -B verify_local.py`；脚本通过公共 lean_runner mutex 并只读复用同版本缓存。独立 Linux/WSL 工程可用固定 lean-toolchain 与依赖锁安装依赖，再运行 verify.sh；本槽未运行这项额外核验。

上游情况：API 列出的未解决注册步骤均为解析估计；本地登记的 `Green65.PrimeMinusOneFinite.seven_block_bound` 不在其步骤列表中。现有父命题 PR #147380 也不是本槽成果。因此不把辅助界以父命题 OMA.solution 提交，不创建会更改精确目标的上游 PR。没有官方 accepted、双仓完成或 CI 成功的主张。详见 upstream-status.json。

## English

This independent Lean formalization proves an elementary finite bound for sets with no positive difference equal to a prime minus one: `card A ≤ 2 * ((N + 6) / 7)`, hence `7 * card A ≤ 2 * N + 12`. Both natural intervals `[0,N)` and integer intervals `[1,N]` are covered. The bound of two points in any seven consecutive positions is attained by `{0,3}`. Only forbidden differences 1, 2 and 6 are needed.

The single local Lean 4.33.1 check passed with the original import, expanded root guards and all seven transitive axiom audits. The allowed axioms are precisely propext, Classical.choice and Quot.sound. This constant density estimate does not establish Green's power density theorem. It is an auxiliary result, with no novelty, priority, shortening, official acceptance or successful CI claim. The auxiliary theorem has no registered upstream step, so no upstream parent proof is submitted.

个人 PR：https://github.com/science-prince/ai-math-research-2026/pull/48，作者 science-prince，目标 main。上游未提交；本槽已停止，等待管理员关闭。
