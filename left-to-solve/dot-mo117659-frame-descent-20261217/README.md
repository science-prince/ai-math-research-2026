# A frame descends to a round two-sphere

**本次入库：** 2026-12-22（北京时间） · **模型：** GPT 6.2 Sol · **Agent/Harness：** Dot（仓库负责人本次确认）

- 个人仓 PR [#221](https://github.com/science-prince/ai-math-research-2026/pull/221) 已合并。原始提交日期 2026-12-17。
- 官方状态：仅个人仓研究阶段；未确认该增量独立投稿。既有相关官方 PR 不代表本阶段获验收。
- 原始归档文本中另有 GPT 6.3 Astra 自报标注；保留其原文作为溯源，当前汇总采用仓库负责人指定标签。


Original row 40, MathOverflow 117659 (2026-12-17). **Paper proof of the original mathematical question using the cited rigidity theorems; no priority claim and no completed official Lean verification.**

Model: GPT-6.3 Astra (persistent). Harness: ChatGPT Dot, native Wider subagent with deterministic source review and independent root proof review.

## Incidence theorem

For an integer d ≥ 2, call d+3 distinct points on a real Euclidean sphere a **d-frame** if every d+2 of them are affinely independent. Their ambient dimension need not be d+1: even d+3 mutually affinely independent points qualify. This convention is essential during descent.

Let n ≥ 2, let Σ be a positive-radius round n-sphere, and let f:Σ→Σ′ be **any** function to a positive-radius round sphere in a finite-dimensional real Euclidean space. If its image contains an n-frame, there is a positive-radius round 2-sphere inside Σ whose image contains a 2-frame. This assertion uses no circle-preservation, regularity or injectivity of f. A round d-sphere inside Σ means a positive-radius section by a (d+1)-dimensional affine flat of its affine hull, and Σ itself is allowed when d=n.

### Proof

Choose the least k in [2,n] such that a round k-sphere S inside Σ contains k+3 marked source points whose images form a k-frame. It exists by picking representatives of the n-frame. If k=2 we are done. Otherwise k≥3. Work inside the (k+1)-dimensional affine hull E of S. Every further nondegenerate flat section of S is a flat section of Σ.

1. **The source marks also form a frame.** If k+2 of them were affinely dependent, their affine span would have dimension ≤k and would lie in a hyperplane of E. The corresponding section is a round (k−1)-sphere: it contains distinct points, so cannot be empty or tangent. Its k+2 image marks are affinely independent, in particular every k+1 of them are, giving a (k−1)-frame contrary to minimality. Smaller subsets of the source marks are independent too, by extending them to k+2.
2. **Local span containment, only where needed.** For *any* k+1 of the source marks, their span L is a hyperplane of E. For every q∈L∩S, f(q) lies in the affine span L′ of the corresponding image marks. Otherwise those k+1 image marks plus f(q) would be k+2 affinely independent points and give a (k−1)-frame as above. No assertion for arbitrary unmarked flats is needed. L′ need not be a hyperplane in the full target space.
3. **A common interior point.** The k+3 source marks in E have a unique affine dependence up to scaling (use augmented vectors (s,1) of rank k+2), all coefficients nonzero by Step 1. Choose x,y with coefficients of the same sign, possible since there are at least six marks. Put H=aff(all marks except x,y). Apply any affine functional vanishing precisely on H to the dependence. Its two nonzero values at x,y must have opposite signs. Thus the open segment xy meets H in a point c strictly inside the ball bounded by S: for 0<t<1, c=(1−t)x+ty satisfies ‖c−center‖²=radius²−t(1−t)‖x−y‖².
4. **Two cuts in three dimensions.** Choose any other two marks a,b. Put K=aff(all marks except a,b) and P=aff(x,y,a,b). K is another hyperplane of E and P has dimension three by Step 1. Both contain the whole line xy and hence c. The common intersection P∩H∩K contains a line through c: restricting two affine equations to a three-flat through a common zero leaves a kernel of dimension at least one. A line through a strict interior point meets S in two distinct points; choose one q. The section P∩S is a genuine round two-sphere. These dimension counts also apply at k=3, when H∩S and K∩S are themselves 2-spheres.
5. **Five marks on this two-sphere.** Write X,Y,A,B,Q for the images of x,y,a,b,q. Step 2 gives Q∈H′∩K′. We have A,B∈H′ and X,Y∉H′, while X,Y∈K′ and A,B∉K′ by target frame independence. Therefore Q is distinct from all four. The four X,Y,A,B are affinely independent. If Q lay in the affine span of any three of them, two would be from one pair and one from the other pair. For instance if Q∈aff(X,Y,A), then Q,X,Y∈K′ and A∉K′ force the coefficient of A to be zero (a nonzero coefficient would express A as an affine combination of Q,X,Y). Thus Q lies on line XY. The same reasoning for the other triples puts Q on line XY or AB. A Euclidean sphere intersects such a secant in exactly its two marked points, impossible. In particular, if Q lies in aff(X,Y,A,B), all four coefficients are nonzero; if Q lies outside that span, no expansion is required. Either way any four of X,Y,A,B,Q are affinely independent, giving a 2-frame. This contradicts k>2 and proves the incidence theorem.

## Application and scope

For the [MathOverflow question](https://mathoverflow.net/questions/117659/), n+2 distinct points of the unit n-sphere lie on some round (n−1)-sphere iff they are affinely dependent: their affine hull then fits in a hyperplane, which cannot be tangent since it contains distinct sphere points. Thus the source question supplies an n-frame in the image. Every round circle in the target lies in an affine two-flat, so meets at most three points of the 2-frame; every circle misses at least two of its five points. In addition every round (n−1)-sphere misses at least two of the original n+3 marked images.

For n≥3 these are precisely the two extra general-position conditions in [Gibbons–Luo, *Weakly Circle-Preserving Maps in Inversive Geometry*, Theorem 1.5](https://arxiv.org/abs/1308.1752). With the original weak circle-preservation hypothesis, that theorem gives a generalized Möbius transformation. For n=2 use the [Gibbons–Luo five-point theorem, *Colorings of the n-sphere and inversive geometry*, Theorem 1.7](https://arxiv.org/abs/1307.5351), also restated as Theorem 2.2 in the first paper. The first paper's reference to Theorem 4.4 uses different numbering; Theorem 1.7 is the number on the linked arXiv copy. This is a mathematical argument relative to those cited results, not an independent formalization of them, and not yet a proof checked against [the exact official Lean statement](https://lefttosolve.com/p/mo-117659/agent.txt). In particular it does not invoke the converse of Lemma 4.1, assume sphere preservation, or weaken the MO conclusion to injectivity.
