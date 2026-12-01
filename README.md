# AI 数学研究 · 2026

Enjoy the charm of AI4Math

这里收录数学题目的 Lean 证明、短证明改进、数学说明和可复现验证记录。每项研究在主分支根目录使用题目名称。打开题目 README 可查看精确目标、来源、证明文件和验证记录。

## 成果索引

短证明的箭头表示题目文档所记对照稿与本稿的有效字符数。验证列注明核验方式，详细条件和回执见各题。

### 数论与数列

| 研究 | 贡献 | 推进 | 验证与证据 |
|---|---|---|---|
| [A001566 的整除奇偶性与模 55 规律](A001566%20%E7%9A%84%E6%95%B4%E9%99%A4%E5%A5%87%E5%81%B6%E6%80%A7%E4%B8%8E%E6%A8%A1%2055%20%E8%A7%84%E5%BE%8B/README.md) | 证明精确归约步骤 H2 | 补全模 55 的两种余数和整除奇偶规律 | Lean 4.33.1 原导入、两种目标守卫和四个公开结论的公理审计通过。[记录](A001566%20%E7%9A%84%E6%95%B4%E9%99%A4%E5%A5%87%E5%81%B6%E6%80%A7%E4%B8%8E%E6%A8%A1%2055%20%E8%A7%84%E5%BE%8B/verification/local-exact-verdict.json) |
| [A004277 的相邻素数间隔证书](A004277%20%E7%9A%84%E7%9B%B8%E9%82%BB%E7%B4%A0%E6%95%B0%E9%97%B4%E9%9A%94%E8%AF%81%E4%B9%A6/README.md) | 形式化相邻素数间隔的有限步骤 | 正偶数间隔 ≤100 的短证从 2486 到 1314 字符，≤128 另有计算证书 | ≤100 通过本机 Lean 精确核验；≤128 通过 Python 独立检查，Lean 超时。[记录](A004277%20%E7%9A%84%E7%9B%B8%E9%82%BB%E7%B4%A0%E6%95%B0%E9%97%B4%E9%9A%94%E8%AF%81%E4%B9%A6/verification/local-exact-verdict.json) |
| [A105751 的高斯整数乘积整除性](A105751%20%E7%9A%84%E9%AB%98%E6%96%AF%E6%95%B4%E6%95%B0%E4%B9%98%E7%A7%AF%E6%95%B4%E9%99%A4%E6%80%A7/README.md) | 证明每个素数整除一个非零乘积虚部 | 将整除性质封装为乘法闭合谓词，统一反射配对 | 本机 Lean 原导入、精确根目标和公理审计通过。[记录](A105751%20%E7%9A%84%E9%AB%98%E6%96%AF%E6%95%B4%E6%95%B0%E4%B9%98%E7%A7%AF%E6%95%B4%E9%99%A4%E6%80%A7/verification/local-exact-verdict.json) |
| [A105751 虚阶乘乘积的素因子](A105751%20%E8%99%9A%E9%98%B6%E4%B9%98%E4%B9%98%E7%A7%AF%E7%9A%84%E7%B4%A0%E5%9B%A0%E5%AD%90/README.md) | 同题独立短证明 | 将因子配对与非零性拆开，从相邻两项选择非零整除见证 | 本机 Lean 4.33.1 原导入、精确根目标和公理审计通过。[记录](A105751%20%E8%99%9A%E9%98%B6%E4%B9%98%E4%B9%98%E7%A7%AF%E7%9A%84%E7%B4%A0%E5%9B%A0%E5%AD%90/verification/local-exact-verdict.json) |
| [A107247 的九阶斐波那契平方和与半素数](A107247%20%E7%9A%84%E4%B9%9D%E9%98%B6%E6%96%90%E6%B3%A2%E9%82%A3%E5%A5%91%E5%B9%B3%E6%96%B9%E5%92%8C%E4%B8%8E%E5%8D%8A%E7%B4%A0%E6%95%B0/README.md) | 证明指定下标的素数与半素数性质 | 七个较小项由素因子列表长度统一核对，584 → 417 字符 | 本机 Lean 精确目标和公理检查通过。[记录](A107247%20%E7%9A%84%E4%B9%9D%E9%98%B6%E6%96%90%E6%B3%A2%E9%82%A3%E5%A5%91%E5%B9%B3%E6%96%B9%E5%92%8C%E4%B8%8E%E5%8D%8A%E7%B4%A0%E6%95%B0/verification/local-exact-verdict.json) |
| [A206911 的调和间隙](A206911%20%E7%9A%84%E8%B0%83%E5%92%8C%E9%97%B4%E9%9A%99/README.md) | 证明相邻排名之差取 2 或 3 | 用 exp(Hₙ)/n 的单调性替代递推比较，2139 → 1683 字符 | 本机 Lean 原始导入与公理审计通过。[记录](A206911%20%E7%9A%84%E8%B0%83%E5%92%8C%E9%97%B4%E9%9A%99/verification/local-exact-verdict.json) |
| [Brocard 有限前段的短证明](Brocard%20%E6%9C%89%E9%99%90%E5%89%8D%E6%AE%B5%E7%9A%84%E7%9F%AD%E8%AF%81%E6%98%8E/README.md) | 证明 1 ≤ n < 40 的精确有限步骤 | 统一前缀证书与见证验证，覆盖 39 个区间，9351 → 1842 字符 | Lean 原导入与根目标审计通过，独立工程 CI 成功。[记录](Brocard%20%E6%9C%89%E9%99%90%E5%89%8D%E6%AE%B5%E7%9A%84%E7%9F%AD%E8%AF%81%E6%98%8E/exact-audit-receipt.json) |
| [Brocard 猜想的大间隙障碍](Brocard%20%E7%8C%9C%E6%83%B3%E7%9A%84%E5%A4%A7%E9%97%B4%E9%9A%99%E9%9A%9C%E7%A2%8D/README.md) | 形式化潜在失例的必要条件 | 加入随平方区间宽度变化的大间隙界、加权计数及条件性尾部准则 | 10 个模块、46 个原生公理审计入口通过；解析估计另列。[记录](Brocard%20%E7%8C%9C%E6%83%B3%E7%9A%84%E5%A4%A7%E9%97%B4%E9%9A%99%E9%9A%9C%E7%A2%8D/verification/local/native-axioms.log) |
| [Carmichael 欧拉函数猜想的素数平方约束](Carmichael%20%E6%AC%A7%E6%8B%89%E5%87%BD%E6%95%B0%E7%8C%9C%E6%83%B3%E7%9A%84%E7%B4%A0%E6%95%B0%E5%B9%B3%E6%96%B9%E7%BA%A6%E6%9D%9F/README.md) | 形式化候选反例的素数平方强制整除 | 给出统一条件和数值推论，同目标独立核心比较 2136 → 1583 字符 | 统一定理、推论和基线均通过 Lean 与三公理审计。[记录](Carmichael%20%E6%AC%A7%E6%8B%89%E5%87%BD%E6%95%B0%E7%8C%9C%E6%83%B3%E7%9A%84%E7%B4%A0%E6%95%B0%E5%B9%B3%E6%96%B9%E7%BA%A6%E6%9D%9F/verification/local-exact-verdict.json) |
| [Erdős 1074 的初始 EHS 数](Erd%C5%91s%201074%20%E7%9A%84%E5%88%9D%E5%A7%8B%20EHS%20%E6%95%B0/README.md) | 已有结果的 Lean 短证明 | 1189 → 1116 字符 | Left to Solve 官方验收通过；独立 Lean CI 成功。[记录](https://github.com/lefttosolve2/open-math-agents/actions/runs/46267501854) |
| [Erdős 137 的近原点强力数障碍](Erd%C5%91s%20137%20%E7%9A%84%E8%BF%91%E5%8E%9F%E7%82%B9%E5%BC%BA%E5%8A%9B%E6%95%B0%E9%9A%9C%E7%A2%8D/README.md) | 形式化 Bertrand 定理导出的近原点排除 | 把原题的潜在强力乘积搜索归约到 n > k | 本机 Lean 精确根目标和四项公理审计通过。[记录](Erd%C5%91s%20137%20%E7%9A%84%E8%BF%91%E5%8E%9F%E7%82%B9%E5%BC%BA%E5%8A%9B%E6%95%B0%E9%9A%9C%E7%A2%8D/verification/local-exact-verdict.json) |
| [Erdős 292 的乘法封闭性](Erd%C5%91s%20292%20%E7%9A%84%E4%B9%98%E6%B3%95%E5%B0%81%E9%97%AD%E6%80%A7/README.md) | 证明最大分母集合的乘法封闭性 | 借有限集的包含与不交性简化构造，766 → 700 字符 | 官方 check-proof accepted；独立 Lean 构建也通过。[记录](Erd%C5%91s%20292%20%E7%9A%84%E4%B9%98%E6%B3%95%E5%B0%81%E9%97%AD%E6%80%A7/verification/verdict.json) |
| [Erdős 292 的单位分数倍增性质](Erd%C5%91s%20292%20%E7%9A%84%E5%8D%95%E4%BD%8D%E5%88%86%E6%95%B0%E5%80%8D%E5%A2%9E%E6%80%A7%E8%B4%A8/README.md) | 证明已知倍增性质的精确目标 | 398 → 368 字符 | 官方 check-proof accepted，含原始声明与公理审计。[记录](Erd%C5%91s%20292%20%E7%9A%84%E5%8D%95%E4%BD%8D%E5%88%86%E6%95%B0%E5%80%8D%E5%A2%9E%E6%80%A7%E8%B4%A8/verification/verdict.json) |
| [Erdős 295 的任意大分母单位分数展开](Erd%C5%91s%20295%20%E7%9A%84%E4%BB%BB%E6%84%8F%E5%A4%A7%E5%88%86%E6%AF%8D%E5%8D%95%E4%BD%8D%E5%88%86%E6%95%B0%E5%B1%95%E5%BC%80/README.md) | 证明存在严格递增且分母任意大的单位分数展开 | 用调和和首次跨越与统一余量递推，2999 → 2525 字符 | 官方原导入、精确根目标和公理检查 accepted。[记录](Erd%C5%91s%20295%20%E7%9A%84%E4%BB%BB%E6%84%8F%E5%A4%A7%E5%88%86%E6%AF%8D%E5%8D%95%E4%BD%8D%E5%88%86%E6%95%B0%E5%B1%95%E5%BC%80/verification/official-verdict.json) |
| [Erdős 318 的单偶数倒数和障碍](Erd%C5%91s%20318%20%E7%9A%84%E5%8D%95%E5%81%B6%E6%95%B0%E5%80%92%E6%95%B0%E5%92%8C%E9%9A%9C%E7%A2%8D/README.md) | 证明唯一正偶数的集合不具 P₁ 性质 | 改在有理数中使用约分后分母的整除性，1278 → 1198 字符 | 本机 Lean 精确目标和公理核验通过。[记录](Erd%C5%91s%20318%20%E7%9A%84%E5%8D%95%E5%81%B6%E6%95%B0%E5%80%92%E6%95%B0%E5%92%8C%E9%9A%9C%E7%A2%8D/verification/local-exact-verdict.json) |
| [Erdős 359 的小值证书](Erd%C5%91s%20359%20%E7%9A%84%E5%B0%8F%E5%80%BC%E8%AF%81%E4%B9%A6/README.md) | 复验贪心序列的前八项 | 以有限前缀证书和唯一性给出独立复现，1257 字符 | Lean 4.33.1 保留原导入，精确根目标和公理审计通过。[记录](Erd%C5%91s%20359%20%E7%9A%84%E5%B0%8F%E5%80%BC%E8%AF%81%E4%B9%A6/verification/axioms.txt) |
| [Erdős 366 的强力数乘积等价](Erd%C5%91s%20366%20%E7%9A%84%E5%BC%BA%E5%8A%9B%E6%95%B0%E4%B9%98%E7%A7%AF%E7%AD%89%E4%BB%B7/README.md) | 形式化素因子指数论证 | 把乘积等价式推广到任意 fullness 阈值 | 本机原导入、精确根目标和公理审计通过。[记录](Erd%C5%91s%20366%20%E7%9A%84%E5%BC%BA%E5%8A%9B%E6%95%B0%E4%B9%98%E7%A7%AF%E7%AD%89%E4%BB%B7/verification/local-exact-verdict.json) |
| [Erdős 539 的余因子种数平方根下界](Erd%C5%91s%20539%20%E7%9A%84%E4%BD%99%E5%9B%A0%E5%AD%90%E7%A7%8D%E6%95%B0%E5%B9%B3%E6%96%B9%E6%A0%B9%E4%B8%8B%E7%95%8C/README.md) | 证明余因子种数的平方根量级下界 | 用交叉相乘证明编码单射，1152 → 1076 字符 | 官方原导入、精确根目标和公理检查 accepted。[记录](Erd%C5%91s%20539%20%E7%9A%84%E4%BD%99%E5%9B%A0%E5%AD%90%E7%A7%8D%E6%95%B0%E5%B9%B3%E6%96%B9%E6%A0%B9%E4%B8%8B%E7%95%8C/verification/official-verdict.json) |
| [Erdős–Straus 方程的定分母因子判据](Erd%C5%91s%E2%80%93Straus%20%E6%96%B9%E7%A8%8B%E7%9A%84%E5%AE%9A%E5%88%86%E6%AF%8D%E5%9B%A0%E5%AD%90%E5%88%A4%E6%8D%AE/README.md) | 形式化首分母固定时的充分必要判据 | 将严格递增的三项分解转为有限约数证书，覆盖整性和正性 | 本机精确目标和公理审计通过；研究 PR 的 verify 成功。[记录](Erd%C5%91s%E2%80%93Straus%20%E6%96%B9%E7%A8%8B%E7%9A%84%E5%AE%9A%E5%88%86%E6%AF%8D%E5%9B%A0%E5%AD%90%E5%88%A4%E6%8D%AE/verification/local-exact-verdict.json) |
| [Giuga 数的三素因子分类](Giuga%20%E6%95%B0%E7%9A%84%E4%B8%89%E7%B4%A0%E5%9B%A0%E5%AD%90%E5%88%86%E7%B1%BB/README.md) | 形式化三互异素数情形的完整分类 | 在无有限搜索截断的范围内推出仅 (2,3,5) 满足局部整除条件 | Mathlib 独立工程通过显式目标和公理审计。[记录](Giuga%20%E6%95%B0%E7%9A%84%E4%B8%89%E7%B4%A0%E5%9B%A0%E5%AD%90%E5%88%86%E7%B1%BB/verification/local-verdict.json) |
| [MathOverflow 17560 的幂次最终整性](MathOverflow%2017560%20%E7%9A%84%E5%B9%82%E6%AC%A1%E6%9C%80%E7%BB%88%E6%95%B4%E6%80%A7/README.md) | 证明幂次整性的尾部推广并推出原目标 | 将所有自然数上的条件放宽为充分大自然数上的条件 | 本机 Lean 原导入、精确目标与公理审计通过。[记录](MathOverflow%2017560%20%E7%9A%84%E5%B9%82%E6%AC%A1%E6%9C%80%E7%BB%88%E6%95%B4%E6%80%A7/verification/local-exact-verdict.json) |
| [Rosen 序列计数下界](Rosen%20%E5%BA%8F%E5%88%97%E8%AE%A1%E6%95%B0%E4%B8%8B%E7%95%8C/README.md) | 简化有限乘积计数的单射步骤 | 1808 → 1579 字符，显式补足 j ≤ x 条件 | 独立工程编译和公理复查记录见验证页。[记录](Rosen%20%E5%BA%8F%E5%88%97%E8%AE%A1%E6%95%B0%E4%B8%8B%E7%95%8C/docs/VALIDATION.md) |
| [埃及分数分母的素数幂障碍](%E5%9F%83%E5%8F%8A%E5%88%86%E6%95%B0%E5%88%86%E6%AF%8D%E7%9A%84%E7%B4%A0%E6%95%B0%E5%B9%82%E9%9A%9C%E7%A2%8D/README.md) | 形式化素数幂分母的排除条件 | 把结论推广到任意满足条件的有限分母集合 | 本机固定 Lean 版本原导入、精确根目标和公理通过。[记录](%E5%9F%83%E5%8F%8A%E5%88%86%E6%95%B0%E5%88%86%E6%AF%8D%E7%9A%84%E7%B4%A0%E6%95%B0%E5%B9%82%E9%9A%9C%E7%A2%8D/verification/local-exact-verdict.json) |
| [拉马努金 τ 函数在 2 处的值](%E6%8B%89%E9%A9%AC%E5%8A%AA%E9%87%91%20%CF%84%20%E5%87%BD%E6%95%B0%E5%9C%A8%202%20%E5%A4%84%E7%9A%84%E5%80%BC/README.md) | 证明 τ(2) = −24 的短证明 | 在稳定后的有限乘积上直接归纳线性系数，549 → 516 字符 | 本机 Lean 精确目标与公理审计通过。[记录](%E6%8B%89%E9%A9%AC%E5%8A%AA%E9%87%91%20%CF%84%20%E5%87%BD%E6%95%B0%E5%9C%A8%202%20%E5%A4%84%E7%9A%84%E5%80%BC/verification/local-exact-verdict.json) |
| [无穷多个纪录素数间隙](%E6%97%A0%E7%A9%B7%E5%A4%9A%E4%B8%AA%E7%BA%AA%E5%BD%95%E7%B4%A0%E6%95%B0%E9%97%B4%E9%9A%99/README.md) | 证明纪录素数间隙的指标集无穷 | 改为先证明纪录间隙的值无界，1068 → 945 字符 | 本机原导入、精确根目标和公理检查通过。[记录](%E6%97%A0%E7%A9%B7%E5%A4%9A%E4%B8%AA%E7%BA%AA%E5%BD%95%E7%B4%A0%E6%95%B0%E9%97%B4%E9%9A%99/verification/local-exact-verdict.json) |
| [费马数整除问题的 16·241ᵏ 残余族障碍](%E8%B4%B9%E9%A9%AC%E6%95%B0%E6%95%B4%E9%99%A4%E9%97%AE%E9%A2%98%E7%9A%84%2016%C2%B7241%E1%B5%8F%20%E6%AE%8B%E4%BD%99%E6%97%8F%E9%9A%9C%E7%A2%8D/README.md) | 证明残余族的三条模必要条件 | 在模 420 周期的 105 个候选类中排除 57 个 | 本机 Lean 根目标与五项公理审计通过，含周期与计数。[记录](%E8%B4%B9%E9%A9%AC%E6%95%B0%E6%95%B4%E9%99%A4%E9%97%AE%E9%A2%98%E7%9A%84%2016%C2%B7241%E1%B5%8F%20%E6%AE%8B%E4%BD%99%E6%97%8F%E9%9A%9C%E7%A2%8D/verification/local-verdict.json) |

### 图论与组合

| 研究 | 贡献 | 推进 | 验证与证据 |
|---|---|---|---|
| [C₆ 的围长](C%E2%82%86%20%E7%9A%84%E5%9B%B4%E9%95%BF/README.md) | 证明六环的围长等于 6 | 用内核判定排除较短闭游走形成简单环，437 → 408 字符 | Left to Solve 官方精确目标和公理检查 accepted。[记录](C%E2%82%86%20%E7%9A%84%E5%9B%B4%E9%95%BF/verification/verdict.json) |
| [Erdős 1171 的颜色数单调性](Erd%C5%91s%201171%20%E7%9A%84%E9%A2%9C%E8%89%B2%E6%95%B0%E5%8D%95%E8%B0%83%E6%80%A7/README.md) | 保留完整量词及独立 universe 的单调性证明 | 1905 → 1791 字符 | Left to Solve 官方 check-proof accepted，带公理审计。[记录](Erd%C5%91s%201171%20%E7%9A%84%E9%A2%9C%E8%89%B2%E6%95%B0%E5%8D%95%E8%B0%83%E6%80%A7/verification/upstream-verdict.json) |
| [Erdős 151 的 K₄-free 图团横截数](Erd%C5%91s%20151%20%E7%9A%84%20K%E2%82%84-free%20%E5%9B%BE%E5%9B%A2%E6%A8%AA%E6%88%AA%E6%95%B0/README.md) | 证明严格 Hall、关联计数和带误差横截界等阶段结果 | 增添 7 个关联计数引理和 403 个正代表、7 个负代表的证书 | 公开 CI 通过 45 个模块、39 个公理审计入口；完整同构覆盖由独立计算核对。[记录](Erd%C5%91s%20151%20%E7%9A%84%20K%E2%82%84-free%20%E5%9B%BE%E5%9B%A2%E6%A8%AA%E6%88%AA%E6%95%B0/verification/ci-46587146705/verification.json) |
| [Erdős 151 的团横截数平方根界](Erd%C5%91s%20151%20%E7%9A%84%E5%9B%A2%E6%A8%AA%E6%88%AA%E6%95%B0%E5%B9%B3%E6%96%B9%E6%A0%B9%E7%95%8C/README.md) | 已有平方根界的 Lean 短证明 | 1013 → 959 字符 | 本机原导入、精确目标和公理审计通过；研究 PR 的 verify 成功。[记录](Erd%C5%91s%20151%20%E7%9A%84%E5%9B%A2%E6%A8%AA%E6%88%AA%E6%95%B0%E5%B9%B3%E6%96%B9%E6%A0%B9%E7%95%8C/verification/local-exact-verdict.json) |
| [Erdős 23 五环吹胀图的二分子图下界](Erd%C5%91s%2023%20%E4%BA%94%E7%8E%AF%E5%90%B9%E8%83%80%E5%9B%BE%E7%9A%84%E4%BA%8C%E5%88%86%E5%AD%90%E5%9B%BE%E4%B8%8B%E7%95%8C/README.md) | 证明原有下界的精确目标 | 简化端点恢复，768 → 677 字符，对照同题稿 714 字符 | 本机原导入、精确目标和公理审计通过。[记录](Erd%C5%91s%2023%20%E4%BA%94%E7%8E%AF%E5%90%B9%E8%83%80%E5%9B%BE%E7%9A%84%E4%BA%8C%E5%88%86%E5%AD%90%E5%9B%BE%E4%B8%8B%E7%95%8C/verification/local-exact-verdict.json) |
| [Erdős 554 的单色五环 Ramsey 数](Erd%C5%91s%20554%20%E7%9A%84%E5%8D%95%E8%89%B2%E4%BA%94%E7%8E%AF%20Ramsey%20%E6%95%B0/README.md) | 给出 R₁(C₅) = 5 的 Lean 短证明 | 与选用基线相比 329 → 308 字符 | 本机原导入、精确目标和公理检查通过。[记录](Erd%C5%91s%20554%20%E7%9A%84%E5%8D%95%E8%89%B2%E4%BA%94%E7%8E%AF%20Ramsey%20%E6%95%B0/README.md) |
| [K₄ 的 Cvetković 值](K%E2%82%84%20%E7%9A%84%20Cvetkovi%C4%87%20%E5%80%BC/README.md) | 证明 K₄ 的 Cvetković 值为 1 | 769 → 576 字符 | 官方原导入、精确根目标和公理检查 accepted。[记录](K%E2%82%84%20%E7%9A%84%20Cvetkovi%C4%87%20%E5%80%BC/verification/official-verdict.json) |
| [Ramsey 数 R(3,4) = 9](Ramsey%20%E6%95%B0%20R%283%2C4%29%20%3D%209/README.md) | 形式化精确值的短证明 | 共享无三角形邻域的度数界、用图映射扩张团，1964 → 1701 字符 | 本机精确目标和公理检查通过。[记录](Ramsey%20%E6%95%B0%20R%283%2C4%29%20%3D%209/verification/local-exact-verdict.json) |
| [三色奇圈 Ramsey 数的下界](%E4%B8%89%E8%89%B2%E5%A5%87%E5%9C%88%20Ramsey%20%E6%95%B0%E7%9A%84%E4%B8%8B%E7%95%8C/README.md) | 证明奇数 n ≥ 3 时 R₃(Cₙ) ≥ 4n−3 | 共享布尔配对判据，4507 → 4090 字符 | 官方原导入、精确根目标和公理检查 accepted。[记录](%E4%B8%89%E8%89%B2%E5%A5%87%E5%9C%88%20Ramsey%20%E6%95%B0%E7%9A%84%E4%B8%8B%E7%95%8C/verification/official-verdict.json) |
| [单位正方形的四点距离种数](%E5%8D%95%E4%BD%8D%E6%AD%A3%E6%96%B9%E5%BD%A2%E7%9A%84%E5%9B%9B%E7%82%B9%E8%B7%9D%E7%A6%BB%E7%A7%8D%E6%95%B0/README.md) | 证单位正方形达到四点距离种数下界 | 用三个对比向量的正交性替代 Gram 行列式，2179 → 2053 字符 | 本机 Lean 精确目标和公理审计通过。[记录](%E5%8D%95%E4%BD%8D%E6%AD%A3%E6%96%B9%E5%BD%A2%E7%9A%84%E5%9B%9B%E7%82%B9%E8%B7%9D%E7%A6%BB%E7%A7%8D%E6%95%B0/verification/local-exact-verdict.json) |
| [平方顶点数的平衡边染色](%E5%B9%B3%E6%96%B9%E9%A1%B6%E7%82%B9%E6%95%B0%E7%9A%84%E5%B9%B3%E8%A1%A1%E8%BE%B9%E6%9F%93%E8%89%B2/README.md) | 证明平方顶点数情形的平衡边染色 | 直接用子类型见证处理截距纤维，671 → 632 字符 | 本机精确目标与公理核验通过。[记录](%E5%B9%B3%E6%96%B9%E9%A1%B6%E7%82%B9%E6%95%B0%E7%9A%84%E5%B9%B3%E8%A1%A1%E8%BE%B9%E6%9F%93%E8%89%B2/verification/local-exact-verdict.json) |
| [正七边形与六角轮不相似](%E6%AD%A3%E4%B8%83%E8%BE%B9%E5%BD%A2%E4%B8%8E%E5%85%AD%E8%A7%92%E8%BD%AE%E4%B8%8D%E7%9B%B8%E4%BC%BC/README.md) | 用共圆性质区分两个构型 | 简化代数收尾，804 → 756 字符 | 返修后官方 check-proof accepted。[记录](%E6%AD%A3%E4%B8%83%E8%BE%B9%E5%BD%A2%E4%B8%8E%E5%85%AD%E8%A7%92%E8%BD%AE%E4%B8%8D%E7%9B%B8%E4%BC%BC/verification/official-exact-verdict.json) |

### 形式化与其他

| 研究 | 贡献 | 推进 | 验证与证据 |
|---|---|---|---|
| [Nisan 布尔函数的敏感度](Nisan%20%E5%B8%83%E5%B0%94%E5%87%BD%E6%95%B0%E7%9A%84%E6%95%8F%E6%84%9F%E5%BA%A6/README.md) | 证明 n 为正的 4 的倍数时敏感度为 n/2+2 | 简化算术与类型转换，2091 → 1901 字符 | 官方验收和独立工程 CI 均通过。[记录](Nisan%20%E5%B8%83%E5%B0%94%E5%87%BD%E6%95%B0%E7%9A%84%E6%95%8F%E6%84%9F%E5%BA%A6/verification/official-verdict.json) |
| [一状态忙海狸 BB(1) = 1](%E4%B8%80%E7%8A%B6%E6%80%81%E5%BF%99%E6%B5%B7%E7%8B%B8%20BB%281%29%20%3D%201/README.md) | 给出一状态忙海狸精确值的短证明 | 统一处理剩余转移的停机时间上界，1246 → 1176 字符 | 本机 Lean 精确目标和公理审计通过。[记录](%E4%B8%80%E7%8A%B6%E6%80%81%E5%BF%99%E6%B5%B7%E7%8B%B8%20BB%281%29%20%3D%201/verification/local-exact-verdict.json) |
| [三维 SIC-POVM 的存在性](%E4%B8%89%E7%BB%B4%20SIC-POVM%20%E7%9A%84%E5%AD%98%E5%9C%A8%E6%80%A7/README.md) | 证明九个 Hesse 向量满足三维 SIC-POVM 条件 | 共享四次幂恒等式，化简 72 个异下标对的内积，661 → 618 字符 | 返修版官方 check-proof accepted，核对原导入、根目标与公理。[记录](%E4%B8%89%E7%BB%B4%20SIC-POVM%20%E7%9A%84%E5%AD%98%E5%9C%A8%E6%80%A7/verification/official-exact-verdict.json) |
| [反正切和的正切与高斯整数积](%E5%8F%8D%E6%AD%A3%E5%88%87%E5%92%8C%E7%9A%84%E6%AD%A3%E5%88%87%E4%B8%8E%E9%AB%98%E6%96%AF%E6%95%B4%E6%95%B0%E7%A7%AF/README.md) | 证明高斯乘积虚实部比值的正切恒等式 | 在 Real.Angle 中处理辐角加法，934 → 822 字符 | 本机原导入、精确目标和公理检查通过。[记录](%E5%8F%8D%E6%AD%A3%E5%88%87%E5%92%8C%E7%9A%84%E6%AD%A3%E5%88%87%E4%B8%8E%E9%AB%98%E6%96%AF%E6%95%B4%E6%95%B0%E7%A7%AF/verification/local-exact-verdict.json) |
| [复张量最大秩的上界](%E5%A4%8D%E5%BC%A0%E9%87%8F%E6%9C%80%E5%A4%A7%E7%A7%A9%E7%9A%84%E4%B8%8A%E7%95%8C/README.md) | 给出最大 CP 秩至多为一般秩两倍的短证 | 用仿射反射让两个秩 r 的张量之和给出任意 T，708 → 564 字符 | 本机原导入、精确目标和公理审核通过。[记录](%E5%A4%8D%E5%BC%A0%E9%87%8F%E6%9C%80%E5%A4%A7%E7%A7%A9%E7%9A%84%E4%B8%8A%E7%95%8C/verification/local-exact-verdict.json) |
| [忙海狸的有限索引](%E5%BF%99%E6%B5%B7%E7%8B%B8%E7%9A%84%E6%9C%89%E9%99%90%E7%B4%A2%E5%BC%95/README.md) | 证明有限符号和状态索引足以计算忙海狸最大运行时间 | 2539 → 2293 字符 | 官方原导入、根目标和公理检查通过。[记录](%E5%BF%99%E6%B5%B7%E7%8B%B8%E7%9A%84%E6%9C%89%E9%99%90%E7%B4%A2%E5%BC%95/verification/official-exact-verdict.json) |
| [有限加性卷积保持多项式次数](%E6%9C%89%E9%99%90%E5%8A%A0%E6%80%A7%E5%8D%B7%E7%A7%AF%E4%BF%9D%E6%8C%81%E5%A4%9A%E9%A1%B9%E5%BC%8F%E6%AC%A1%E6%95%B0/README.md) | 证明等次数实多项式的有限加性卷积保持次数 | 翻转求和索引并单独取首项，509 → 463 字符 | 本机 Lean 精确目标和公理核验通过。[记录](%E6%9C%89%E9%99%90%E5%8A%A0%E6%80%A7%E5%8D%B7%E7%A7%AF%E4%BF%9D%E6%8C%81%E5%A4%9A%E9%A1%B9%E5%BC%8F%E6%AC%A1%E6%95%B0/verification/local-exact-verdict.json) |

## 验证与复现

从各题 README 开始，按该题记录的 Lean 和 Mathlib 版本复验。提交源码、依赖及来源说明、官方回执和本地验证记录随题目保存，材料以对应项目所列清单为准。

本地编译、平台验收和合并分别记录。Brocard 的大间隙障碍、Erdős 137 的近原点障碍和 Erdős 151 的关联计数等目录收录阶段成果，结论范围见各题 README。许可与原作者署名见随题目发布的 LICENSE、NOTICE 和来源说明。

## 提交新研究

在主分支根目录按题目名称建目录，例如 [Erdős 1171 的颜色数单调性](Erd%C5%91s%201171%20%E7%9A%84%E9%A2%9C%E8%89%B2%E6%95%B0%E5%8D%95%E8%B0%83%E6%80%A7/README.md)。研究 PR 以题目名为标题，目标分支为 main。将 README、Lean 源码、版本记录和复现说明放入题目目录，专用工作流在 .github/workflows 下引用该题的根目录路径。

## Research records

The project directories sit at the root of the main branch. Each README describes the exact formal target, the scope of the contribution, and the available verification evidence. Local compilation, platform acceptance, and merge status are separate milestones.
