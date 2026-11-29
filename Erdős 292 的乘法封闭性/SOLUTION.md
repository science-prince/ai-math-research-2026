# 证明解读 · Proof explanation

## 中文

定义集合 A。自然数 n 属于 A，当且仅当存在一个有限分母集合 S，其中每项都在 1 到 n 之间，n 属于 S，而且 S 中各项倒数之和为 1。命题是对任意 m、n，若 m 和 n 都属于 A，则 mn 也属于 A。 [固定上游定义与命题](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/292.lean#L34-L74)

取 m 与 n 对应的分母集合 S、T。把 S 中的 1/m 换成 T 所给分解乘以 1/m 后得到的单位分数。新分母集合为

`U = (S.erase m) ∪ {m * t | t ∈ T}`

S 中留下的分母都小于 m，而新增分母都至少是 m，所以两部分不相交。新分母都在 1 到 mn 之间，mn 也在集合中。新增部分的倒数之和等于 T 的倒数和乘以 1/m，刚好补回删掉的一项。这个构造也覆盖 m = 1 或 n = 1。

例如 m = n = 6 时，取 S = T = {2, 3, 6}，新分母集合为 {2, 3, 12, 18, 36}，其倒数之和为 1。

精简后的 Lean 证明用 `union_subset` 与 `image_subset_iff` 证明分母范围，用反对称性排除两部分的交点，再用 `simp_all` 合并倒数和式。 [已验收的 Lean 提交](submission/Erdos292.erdos_292.variants.mul.lean)

## English

Let A be the set of positive integers n for which 1 can be written as a sum of distinct unit fractions with largest denominator n. The theorem states that mn belongs to A whenever m and n belong to A.

Choose denominator sets S and T with largest elements m and n, respectively. Remove m from S and adjoin the elements mt for t in T. Each remaining element of S is less than m, and each scaled element is at least m. All denominators are between 1 and mn, and mn occurs because n belongs to T. The new terms have reciprocal sum 1/m, which replaces the removed term. This argument also covers m = 1 and n = 1.

For m = n = 6, the representation with denominators {2, 3, 6} gives the new set {2, 3, 12, 18, 36}. The shorter Lean proof handles the two range conditions directly, proves disjointness by antisymmetry, and simplifies the reciprocal sum. [Accepted proof](submission/Erdos292.erdos_292.variants.mul.lean)
