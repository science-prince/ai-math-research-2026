# Erdős 583 H3: exact path number of independent-twin bouquets

**One new scoped research stage; not an unrestricted official proof.** Dot / Wider, native GPT-6.2 Sol (max), 22 December 2026 Beijing. Personal archive only; no official submission or acceptance.

## Scope and continuity

The user’s actual Dec 20 Value 02 list names [Erdos583.erdos_583.R3.H2.R1.H3](https://lefttosolve.com/p/Erdos583.erdos_583.R3.H2.R1.H3). The live [agent TXT](https://lefttosolve.com/p/Erdos583.erdos_583.R3.H2.R1.H3/agent.txt) retrieved during this run asks for all connected simple graphs of even order (n>6), having Δ ≥ 3 and satisfying the cyclic-complement guard, to admit at most (n/2) nonempty simple paths partitioning the edges. The exact proof file on official main returned 404; its [registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos583.erdos_583.R3.H2.R1.lean) exists. Official [#260507](https://github.com/lefttosolve2/open-math-agents/pull/260507) is an open Walecki run-count reduction; user’s own Gemini [#330673](https://github.com/lefttosolve2/open-math-agents/pull/330673) is an open forest/parity reduction, not an exact H3 proof. Neither was counted or rerun.

This is distinct from the earlier personal clique-plus-center [#283](https://github.com/science-prince/ai-math-research-2026/pull/283), common-pivot Walecki brush [#286](https://github.com/science-prince/ai-math-research-2026/pull/286), and DAG fibre-track [#295](https://github.com/science-prince/ai-math-research-2026/pull/295) stages (actual PR bodies checked). The ordinary [block graph theorem](https://www.aimspress.com/article/doi/10.3934/math.2025066) is different: a twin blowup of a mixed bouquet can be 2-connected and contain induced 4-cycles; a 4-cycle petal induces K4,4 after doubling. With at least three cycle petals, the whole twin bouquet is 2-connected and its maximum block degree is at least 12. No assertion of publication priority or a general Gallai theorem is made. The result below is a sharp quantitative claim for an explicit graph class.

## Theorem and H3 scope

Let (B) be obtained by identifying one chosen vertex of each of (c) cycles (length at least 3) and one endpoint of each of (a) nontrivial paths, with no other overlaps or edges. Assume c + a ≥ 2. Replace each vertex of (B) by two independent twins, and replace each edge by all four cross edges. The resulting simple graph `G = B[I₂]` has **exact path number (2c+a)**. If (B) is one cycle or one nontrivial path, the respective path numbers are 3 and 2, so the condition on the number of branches matters.

For c + a ≥ 2, (G) is connected: any original walk lifts; twin vertices are linked via a common neighbour. Its even order is `N = 2(1 + Σᵢ(ℓᵢ−1) + Σⱼsⱼ)`, where cycles have ℓᵢ vertices and arms have sⱼ edges. The center degree is 4c + 2a ≥ 4. The complement contains a triangle: take the two twins of a noncentral vertex in one branch and one vertex of another. They cannot all have their pairs within the cyclic-adjacency graph of any cyclic ordering on N ≥ 6 vertices. Thus when (N>6) these graphs have the literal H3 guard, and 2c + a ≤ N/2 − 1. None of this resolves H3 for general (G).

## Two-track open-arm gadget

Label the two vertices of each consecutive block of a doubled path 0 through n by (A_j,B_j); n ≥ 1. Start with two paths from (A_1) to (A_0): (A_1,A_0), and (A_1,B_0,B_1,A_0). The light path avoids the other twin (B_1), which occurs on the heavy path. To add block (j+1), prepend (A_{j+1}) to the old heavy path from (A_j), and prepend (A_{j+1},B_j,B_{j+1}) to the old light path from (A_j). The two new paths exactly account for all four links between consecutive blocks. They are simple: the old light path avoids (B_j), and the new block was unused. These paths become the new light and heavy paths respectively. The roles switch at every extension, so the two terminal spare twins (B_0,B_n) occur in different tracks if (n) is even and together in the heavy track if (n) is odd. This gives the arm portal at (A_n), after reversing the original arm labeling when needed.

## Odd-cycle closure

Open the clasp between blocks (0) and (n), where the cycle has (n+1) vertices and (n) is even. The open heavy path from (A_n) avoids (B_0). Prepend (B_0) to that path. The three remaining clasp edges make (A_n,A_0,B_n,B_0), which becomes the heavy portal at (A_n). The light path remains unchanged and avoids (B_n). These three paths are simple and partition every edge.

## Even-cycle closure

The cycle has n + 1 ≥ 4 vertices with (n) odd. On all ordinary consecutive links use the straight matching in the first cycle and the crossed matching in the second. On the closing clasp reverse those choices. Each lane has an odd number of switches (respectively 1 and (n)), so each cycle traverses all doubled vertices exactly once. At block 0 use primary port (B_0) and spare (A_0). Remove (B_0 A_n) from the first Hamilton cycle and (A_n B_{n-1}) from the second. The first Hamilton path can be oriented from (B_0) (heavy portal), and the two deleted edges form (B_0,A_n,B_{n-1}) (light portal). The second Hamilton path is the third path. The paths partition all edges, and the light portal avoids (A_0).

## Cyclic assembly and sharpness

Relabel the primary ports of all branches as (u) and the spare ports as (v), and assign pairwise disjoint labels to all other vertices. Regardless of parity each local pair has two distinct paths starting at (u), exactly the light one avoiding (v). For cyclically ordered branches (i), concatenate the reverse of light (i) with heavy (i+1) by identifying their common start (u). Distinct branches share no vertices other than (u,v); the lack of (v) in the light path means each joined path is simple. For two branches this uses the two opposite pairings between distinct branches, so it still works. Every light and heavy path is used exactly once; the third path in each cycle stays. Thus the number is (c+a+c). The degree of (u) is (4c+2a), and a simple path uses at most two edges at (u); the construction meets that lower bound. In every optimum, both central twins therefore occur as interior vertices of every path. For one cycle, two paths on 2ℓ vertices have at most 4ℓ − 2 edges versus 4ℓ to cover. The three-path constructions meet the lower bound. For a single path, maximum degree four gives the lower bound 2 if it has at least two links, and a single doubled link is a 4-cycle, also requiring 2.

## Verification

Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, `--threads=1 --trust=0` on the exact frozen source, exit 0, 32 checked declarations with only standard axioms. These include all odd/even petal edge-count identities, simplicity and portal requirements; the open arm; edge-load preserving splices, symbolic cyclic pairing, mixed exactness with the stated local data and central incidence; and the degree lower bound. The conversion between branch-labelled records and the usual simple graph, and verification of the canonical H3 hypothesis/scope, are explained above in ordinary mathematics; no Mathlib bridge or full stock OMA checker claimed. The independent exact Python replay validates graph edges against adjacency generated from cycles and arms, checks all paths nonempty and simple, the connectivity and complement witnesses, and tight central degree. It covers 157 individual branches and 4,400 mixed bouquets with 23,980 constructed paths and 685,652 graph edges. No Lean reliance on the Python census.

### Reproduce

Save each named fenced source with its final LF. Then run:

```sh
lean --threads=1 --trust=0 TwinBouquet.lean
python3 -B ReplayBouquet.py
sha256sum -c SHA256SUMS
```

