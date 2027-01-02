# A354971: exact sharp bounded square-crossing audit

This is a computational mathematics stage toward
[Left to Solve A354971](https://lefttosolve.com/p/oeis-a354971), not a Lean
proof, a stock-checker receipt, or an official submission. The official
first-crossing reduction and its split at q=304 are pre-existing and credited
to their original contributors. The larger child and all-order surjectivity
are not settled.

Use the one-based recurrence from [OEIS A354971](https://oeis.org/A354971):
a(1)=1, a(2)=0, and a(n) is the number of previous occurrences of
a(n−1−a(n−1)). Let I_q be the integers (q−1)² < m ≤ q², and S_q the
largest of the first-occurrence indices for m in I_q.

For each q from 4 through 304, exact chronological replays give S_q,
its witness m, and the maximal value P_q at indices strictly before S_q.
Set H_q=P_q+1. Then H_q is the **least integer first-crossing threshold**
which guarantees that I_q has appeared by that first crossing:

* If the threshold is at least H_q, no index before S_q can cross it,
  and all the interval's integers are present at S_q.
* If the threshold is below H_q, a crossing already happened before S_q;
  the last witness is absent at that crossing.
* The official uniform unboundedness result ensures that the first
  crossing exists. The implication for the first-crossing leaf itself
  does not need this existence or an upper bound on the crossing time.

The two replays give all 301 intervals, covering 92,407 values.
They stop after index **3,824,904,624**, when 92,394 occurs for the first
time and completes I_304. Then H_304=92,729 rather than the sufficient
height 4·304²=369,664. Here are three exact uniform comparisons on
the checked range:

| Comparison | Largest over 4 ≤ q ≤ 304 | Attained at |
|---|---:|---:|
| H_q / q² | 21/16 | q=4 |
| (H_q−q²) / q | 154/43 | q=43 |
| H_q−q² | 462 | q=227 |

In particular q²+4q suffices throughout this bounded range, and no
smaller *integer* linear coefficient does. The maximum normalized threshold
21/16 is exact for the same range, not an asymptotic claim. The original
4q² first-crossing implication for the bounded child follows a fortiori
as independently reproducible numerical evidence.

## Independent replay and source identity

The public matching files are the official
[H3 statement](https://github.com/lefttosolve2/open-math-agents/blob/77d17b083bb03ee66e6ff3485fb379b6ae10c449/reductions/oeis-a354971.R1.lean)
(blob 70446160687a68aaa61d0511b50b2bb43e9850e0) and
[split at q=304](https://github.com/lefttosolve2/open-math-agents/blob/77d17b083bb03ee66e6ff3485fb379b6ae10c449/reductions/oeis-a354971.R1.H3.R1.lean)
(blob 23bc444da7dfd8065aa2fedbe38af3f6bafadf86).
The target being audited is the bounded statement R1.H3.R1.H1, not the
already formalized growth or initial-nine child.

- C++ uses a fixed 2²⁰-slot circular history and chronicles the first
  crossing online whenever any interval threshold is reached. It guards
  the lookup-index range and pauses at the first complete coverage,
  not at an inferred runtime estimate.
- Independent C uses a 500,003-slot alternating double-block history.
  It checks each occurrence against the historical record and records
  the most recent first witness per interval. The two implementations
  share neither history layout nor active-interval crossing check.
- The scalar comparison requires both full records, all 304 interval
  rows (including the first three controls), and both rolling digests
  to match. The full chronological digest is 12b99fc9109027e6, the first
  witness digest aa1822503546f580. Hashes are replay fingerprints, not the
  reason for the mathematical deduction.
- The memory bound follows from the recurrence itself: the lookup is
  i−(previous value+1); each program refuses to iterate if that look-back
  reaches beyond a stored block/ring or the one-based history. Occurrence
  counters keep global totals, not only counts inside the stored tail.
  Value and counter bounds are checked before each update.

To reproduce, compile each source with optimisation and run with cap
8000000000, saving stdout separately for the comparison script.
The raw successful outputs are included as square-full.actual.log and
square-replay.actual.log; square-comparison.actual.log contains the
independent comparator's result.

The longest equal-value run in this prefix is four (first at a(17)),
which is only a secondary finite check and does not prove the OEIS run
conjecture. The historical record for this prefix is 92,728 at index
3,824,874,446.

[Independent q≤448 extension](q448/Q448.md): the two exact replays complete at 17,923,851,815 indices; 200,695 target values, all 445 target intervals, and the same sharp integer coefficient 4. The added intervals 305–448 are numerical evidence for a finite slice of the unbounded child, not a proof of that child.
