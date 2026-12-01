# 八顶点无三角形图的适配着色证书

独立标准库 Python 验证器核对全部 410 个同构类：403 个可适配，7 个不可适配。
核对包括 3886 条边增广封闭同构、794 对经度数筛选后的非同构检查、15,360 条删边赋值和外部图表交叉匹配。
三个边极小障碍各有十条边。历史分类说明见 `../reports/eight-vertex-classification-20261130.md`。

```bash
python3 scout-local/verify_certificates.py
```

在父工程目录运行上述命令，无需网络。原始图表来源及 SHA-256 见 `sources.json`。
二进制删边赋值表与原始 JSON 均逐字节保留，Git 的换行转换已对此目录关闭。

生成器 `generate_lean.py` 将原来的单模块计算拆成 36 个 Lean 模块。
正证书检查具体的近二分划分；负证书以固定边着色下的两条矛盾传播路径给出，
不在 Lean 内枚举所有任意边着色。Python 另外独立核对全部 1792 个负证书顶点赋值及 92 个传播步骤。

`CatalogueCertificate.lean` 证明的是明确列出的代表图的性质，
**没有 Lean 同构覆盖完备性定理**。即使全部代表证书通过内核检查，
410 类穷尽性的依据仍是独立的有限计算。

`../scripts/verify.sh` 将顺序核验这些模块并审计公开定理；
Python 的 `verification.json` 自身不是 Lean verdict。
本地表样例检查没有覆盖完整表；随后完整 36 模块已在
[CI 46587146705](https://github.com/science-prince/ai-math-research-2026/actions/runs/46587146705)
通过内核检查，下载并核对的公理审计见
[`../verification/ci-46587146705/`](../verification/ci-46587146705/verification.json)。
Python 回执中的 `compiled: false` 仅说明该 Python 进程没有启动 Lean；
Lean 核验依据是独立的 CI 和审计附件。
