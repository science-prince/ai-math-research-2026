# The non-strongly-four-connected order-twelve case

**Theorem.** Every tournament on twelve vertices which is not strongly four-vertex-connected admits 18 arc-disjoint transitive triangles, attaining the conjectured lower bound \(B(12)\). Here “strongly four-vertex-connected” means that deleting any set of at most three vertices leaves a strongly connected digraph. No claim is made here for the strongly four-vertex-connected order-twelve case or for all orders in the [Yuster conjecture](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament). This is a reproducible computer-assisted subclass, not an official LeftToSolve submission or a formalization of the full conjecture.

## Exact scope

The property above is equivalent to containing a non-strongly-connected induced nine-vertex subtournament. One direction deletes the complement of the nine-core. For the other, a non-strongly-connected deletion with at most three omitted vertices has a nontrivial one-way cut, by the total order of the strongly connected components of a tournament. If fewer than three vertices were omitted, keep one vertex on each side of that cut and delete further vertices until nine remain. The one-way cut survives. In particular, any twelve-vertex tournament having a vertex of outdegree or indegree at most three belongs to the proved class: choose the vertex and any eight of its neighbours in its majority direction. This sufficient condition is not the definition of the class.

## Exact coverage and reproducibility

The certificate machinery from [ODD_ROOTS_AND_ORDER12.md](ODD_ROOTS_AND_ORDER12.md) is unchanged: for each nine-core and every unordered pair of 512 possible attachment masks, certify a 15-triangle packing for both directions of the designated new pair. Its leave on ten active vertices is a disjoint union of cycles, and an exhaustive ten-edge orientation table proves that **any** third attachment can add three triangles using a matching of three suitable leave edges. A witness geometry applies to a Cartesian group of attachment masks; its old triangles, leave and selected pair are checked literally as it is generated. The Python transitive-core audit there gives an independent replay of this mechanism. Thus no search for a particular third attachment is assumed to suffice for all third attachments.

From the ordinary tournament class counts \(a_n\), the strong class counts \(s_n\) satisfy \(a_0=1,\ a_n=\sum_{j=1}^n s_j a_{n-j}\), since the strongly connected components form a **uniquely ordered** sequence. This gives \(s_8=6,008\) and \(s_9=178,133\). There are \(a_9-s_9=191,536-178,133=13,403\) non-strongly-connected nine-core classes. The preceding bound of seven covered 1,387 classes in 739 reversal representatives. Every new core with a component of size eight has that strong component and one singleton, which may precede or follow it. Reversal exchanges the placements, so exactly 6,008 new reversal representatives suffice. The union therefore has 6,747 reversal representatives; every representative covers all 131,328 unordered root-mask pairs. The corresponding 1,760,189,184 old-class/mask cases are counted symbolically as rectangles, not claimed as separately emitted certificates.

The seven contiguous new slices partition \([0,6008)\). They account for 998,877 positive geometries and 3,963,774 cyclic visits. Each slice finished with exit status zero and all its representative masks closed. Their total measured wall time was 360.618 seconds (377.050 user CPU seconds on this executor). Including the earlier strong-component-size-seven runs accounts for 1,126,027 positive geometries and 4,192,192 cyclic visits. The raw slice outputs include a deterministic per-slice digest. The independent summary checker reconstructs class counts from the convolution above and verifies precisely the contiguous complete coverage, not just totals.

## Commands

```sh
node audit_new_eight_component_cores.js 0 6500 20160 6123453 560 0 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 900 560 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 1000 1460 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 900 2460 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 800 3360 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 900 4160 scc8only
node audit_new_eight_component_cores.js 0 6500 20160 6123453 948 5060 scc8only
python3 verify_eight_component_slices.py
```
