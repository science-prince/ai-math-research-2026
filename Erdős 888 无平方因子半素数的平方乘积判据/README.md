# Erdős 888：无平方因子半素数的平方乘积判据

**2026-12-12 投稿核对。** 精确 H2 的单文件稿已通过 Lean 验证，已发出[官方批次 PR #271452](https://github.com/lefttosolve2/open-math-agents/pull/271452)，待官方裁决。

本稿是已有组合结论的直接 Lean 短证明，精确覆盖平台归约步骤 `Erdos888.erdos_888.variants.semiprimes.R1.H2`，另公开无序情形的充要条件和原题 `RequiredCondition` 接口。不是新的数学定理，也不认领 Erdős 888 或其半素数渐近下界的首次证明。

设每个 (a,b,c,d) 都是两个**不同**素数的乘积。本稿证明

\[
\operatorname{IsSquare}(abcd)
\iff ab=cd\ \lor\ ac=bd\ \lor\ ad=bc.
\]

若另有 (a\le b\le c\le d)，则必有 (ad=bc)。因此，任取有界的无平方因子半素数集合，都满足原题定义的集合条件。这正是 Cambie–Weisenberg 半素数下界构造的组合核心；渐近计数仍须使用另一个独立步骤 H1，本稿不证明它。原问题及半素数下界已有他人的结果，不能把本稿描述成仍开放原题的新解。

“不同素数”不是额外削弱：原平台 H2 已要求每对素数严格递增。该条件不可直接删除，例如四个素数平方 (4,9,25,49) 的总乘积为 (210^2)，但 (4\cdot49\ne9\cdot25)。

## 贡献与比较

- `Proof.lean`：直接使用 Mathlib 的 `Squarefree` 整除性质；先消去共同素因子的平方，再用“半素数若整除两个素数的乘积，则等于整个乘积”收束。无需旧 H2 稿的专用三角引理。
- `ExactH2.lean`：保留原 `OMAReductions.R_Erdos888_erdos_888_variants_semiprimes_R1` 导入，验证原 `_root_` H2 及完整展开量词的声明。
- `Audit.lean`：验证新充要条件、原集合条件接口的展开根声明，以及公开结果的传递公理。父渐近目标仅通过 `type_of%` 引用其类型，未使用其证明值。

与 main 中 OrangeHeadz 的已合并 H2 证明（PR #2643）比较：**5052 → 4659 个有效字符，减少 393，约 7.78%**。统计剔除注释、空白和导入；纳入各自所需的全部辅助证明。本稿连充要条件的逆向也计入，仅剔除不被 H2 使用的 `requiredCondition` 包装和审计声明。参见 `verification/comparison.json` 和 `compare.py`。

**更强已有框架：** 当前 main 的完整半素数证明包含 `OMA.SemiprimeRigidity.small_squarefree_pairing`，覆盖“素数或无平方因子半素数”。本稿只处理精确的半素数 H2，范围较窄；不把完整主文件中庞大的素数定理移植算入短证分母，不宣称数学加强或全站最短。它与旧稿共享自然的素因子配对思路；独立推导记录先于读取该 H2 证明保存在 `source/independent-attempt.md`。

## 验证

Lean 固定为 `leanprover/lean4:v4.33.1`；Formal Conjectures 固定为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；Mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`。

本地精确验证结论以 `verification/local-exact-verdict.json` 为准；真实失败及成功日志均保留。公理检查只允许 `propext`、`Classical.choice`、`Quot.sound`。发布版源码 SHA256 见 `SHA256SUMS`，同题对照稿也经过原导入和原根 H2 审计。

官方 PR、官方 CI 和官方验收均不需要，且本次未创建或重试。个人 CI 的实际状态见个人 PR；不能把未运行或仍运行中的任务说成通过。

## 复现

在独立目录中安装上述 Lean 工具链，进入本题目录，然后运行：

```bash
lake exe cache get
bash verify.sh
```

题目**根目录**的 `lake-manifest.json` 固定完整依赖，与 `lakefile.toml` 一致；不依赖仅放在 `source/` 的清单。`verify.sh` 构建所需原模块，重新编译原导入审计与精确 H2，并检查全部四个公开结果的传递公理。

本机已有共享同 pin 缓存时，在原 worker 目录用以下入口复验；所有重型调用都经过公共互斥锁，输出写入本题目录：

```powershell
& 'D:/Anaconda3/envs/selfcontrol/python.exe' -X utf8 ./check_bundle.py
```

该入口依赖本机 `小题狂练/_manager` 目录，属于本地验证工具；干净环境应使用上面的 Lake 工程。干净环境是否实际执行过，以 CI 回执为准。

## Sources and scope (English)

The theorem characterizes square products of four squarefree semiprimes by the three equal-product pairings. The ordered corollary proves exactly the existing H2 reduction, and the finite-set interface supplies the rigidity condition required by the semiprime lower-bound construction. The mathematics is known. The contribution is a smaller direct Lean proof and explicit interfaces, not an original solution of the parent asymptotic theorem.

The construction is credited to Stijn Cambie and Zachary Weisenberg in Formal Conjectures. Steven Enamakel (`senamakel`) supplied the platform reduction, OrangeHeadz supplied the merged H2 proof, and the stronger prime-or-semiprime framework is credited in the retained main excerpt to the `plby/lean-proofs` authors. See `SOURCES.md` and `NOTICE` for exact pinned sources and license attribution.

## 单文件投稿稿

在保留原始归约导入的单文件中复用了已核验的半素数证明。对照主线为 5115 个有效字符，压缩后为 4715 个字符。精确 H2 根目标和传递公理已通过 Lean 验证。[提交源码](submission/Erdos888.erdos_888.variants.semiprimes.R1.H2.lean) · [验证记录](verification/submission-exact-verdict.json) · [投稿对照](../%E6%8A%95%E7%A8%BF%E5%AF%B9%E7%85%A7.md)
