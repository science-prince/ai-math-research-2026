# Erdős 1186：单色等差数列密度的新短证明

- **正式题目 ID：** `Erdos1186.erdos_1186.variants.van_der_waerden`
- **类型：** 已知结果的 Lean 短证明改进；不是首次解决原题或新的开放问题。
- **研究/提交：** 2026-12-30，北京时间；dot+GPT6.2sol（Wider）
- **官方 PR：** [lefttosolve2/open-math-agents #410060](https://github.com/lefttosolve2/open-math-agents/pull/410060)，已创建，尚待官方后续检查/合并及记功。
- **原证明：** @luciusacarr；Hales–Jewett 线方法的先前缩短 @mnewlin；原稿 Credit 和 Source 字段逐字保留。第一解答的贡献归原作者。

## 数学改进

固定长度 $k\ge 2$。原证明利用 Hales–Jewett 定理在统一大小的盒内找到单色等差数列。这里保留这一部分，用更直接的带标签计数代替原稿中通过模运算选取特殊膨胀系数的单射。

取统一界 $M$，令 $K=M(k-1)+1$ 和 $q=\lfloor n/K\rfloor$。每个 $(A,D)\in[1,q]^2$ 给出一个盒内单色等差数列，其起始参数和公差参数为 $b,s$，其中 $0\le b\le M(k-1)$ 且 $1\le s\le M$。将其映射到

$$
 ((A+Db,Ds),(b,s)).
$$

这是单射：由标签和公差 $Ds$ 恢复正整数 $D$，再从首项恢复 $A$。标签空间至多 $KM$ 个，因此

$$
 q^2\le KM\,\operatorname{monoCount}(k,n,c).
$$

再用 $n\le 2Kq$ 得到对所有充分大 $n$ 的一致正密度下界，完整证明原有 liminf 命题。此处不宣称首次证明该结果或改进最优常数。

## 严格核验

实际官方 `tools/prooflen.py` 的规范计数：**3670 → 3324**（减少 346，约 9.43%）；保留全部原 Credit/Source，超过至少 5% 且 20 字符的门槛。

在用户授权的免费 CircleCI standard Docker large runner，pipeline #585 / job39 中实跑未修改的 `tools/check.sh`，本文件得到 **EXIT 0 / accepted**，`OMA guard: ok`，仅依赖 `propext, Classical.choice, Quot.sound`。同一批其余文件曾失败，整个 job 的 exit1 不改变此文件的独立 accepted verdict。本文件的 checker 耗时 28.84 秒（Lean 14.11 秒）。

- 验证时 OMA commit `e6fe8c84e9b3ed369b87b0af465130b40db90468`。
- 官方 checker blob `d399e72ec239fd59ca92b7bc720d42580d471c12`。
- FormalConjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Lean 4.33.1，Mathlib cache 8690/8690。
- 准确提交 Lean 源 SHA-256 `4330e099a94973bc52a8f0314937e6db6946f3acbcc79753bbf8c36f6d9853cc`。
- [原始 CI verdict artifact](https://output.circle-artifacts.com/output/job/09e9bc95-5c57-4165-be36-8c59ddbbb9bd/artifacts/0/exact-stock-verdicts/Erdos1186.erdos_1186.variants.van_der_waerden.lean.json)；同目录保留原始 JSON 内容和核验日志。
- 复验方式：在上述 OMA 快照与 FormalConjectures pin（已取 Mathlib cache）中，把本目录的 exact Lean 文件放入 `proofs/Erdos1186.erdos_1186.variants.van_der_waerden.lean`，执行 `OMA_FC=/path/to/formal-conjectures bash tools/check.sh proofs/Erdos1186.erdos_1186.variants.van_der_waerden.lean verdict.json`。不改变任何原版工具或命题。
