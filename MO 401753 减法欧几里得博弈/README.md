# MO 401753 · A necessary residue sieve for the six-power seed

**Unfinished research stage** · Wider / dot+GPT6.2Sol(max) · 2026-12-31.

Let \(D=\{1,2,4,8,16,32\}\) in Bacher's subtractive Euclidean game. Any larger hereditary-\(P\) extension \(D\cup\{x\}\) must satisfy \(x\ge1270\) and one of **60 necessary residues modulo 13,440**. Thus the extension set has upper natural density at most \(1/224\). These are **not** 60 verified extension classes: the all-size test is unknown on their entire tails. This does not establish the maximality of \(D\), or construct or rule out an infinite hereditary-\(P\) set. There is no Lean/stock or official PR here.

Credit Roland Bacher for the [original question](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm/518491), and Yuanhongde Wang for the [public independent extension procedure and computations](https://github.com/zianyan233/mo-open-problems-notes/tree/ecf798486003fe5f9180364b9d18e3ba8e11fba7/mo-401753). In particular, the published eventual periodicity method, the 113 tail classes for the five-power seed, and the sweep excluding every extension of \(D\) through **50,000,000** are prior results. Their report explicitly leaves the final extension classes of \(D\) undetermined. The small-prefix witness replay here makes the residue argument self-contained, and is not an improvement of their numerical sweep bound.

At official main [7692689f](https://github.com/lefttosolve2/open-math-agents/tree/7692689f27d953c52bd7fd01a2a9ab02baebbcb3), the original proof and exact factorial-spacing return leaf `mo-401753.R1.H1.R1.H2.R1.H2` proof and next reduction are absent; listed open #223090 is another R2 branch. The finite locality proof already exists on official main (blob `c64d3da01ce7fed88e409bcc98604e6ffd64939a`, credit @remuonageru and Yuanhongde Wang); the general eventual periodicity theorem is not a contribution here. This fixed-seed result does not address the separate factorial-spacing H2.

## 1. Two scaled five-power tests

Write \(E=\{1,2,4,8,16\}\). The pair \(\{1,x\}\) has \(x\) forced moves, so it is \(P\) exactly for even \(x\). Multiplying all numbers by a positive common integer preserves all moves and outcomes. If \(D\cup\{x\}\) is hereditary \(P\) with \(x>32\), then both
\[
 E\cup\{x\},\qquad E\cup\{x/2\}
\]
must be hereditary \(P\): one comes from deleting \(32\), the other from deleting \(1\) and dividing by \(2\).

The [flat window replay](D5WindowAudit.js) independently recovers the published finite extension profile of \(E\). The closure of all its nonempty subsets under internal moves has 1,036 rows. For a row \(A\) put \(f_A(n)=1_{P(A\uplus\{n\})}\), with \(f_A(0)=1_{P(A)}\). For \(n>\max A\), one has the exact Boolean recurrence
\[
 f_A(n)=\bigwedge_{A\to B}\neg f_B(n)\ \wedge\
         \bigwedge_{a\in A}\neg f_A(n-a).
\]
The audit evaluates the initial columns by the literal game and all later columns in order of increasing row sum. It checks exact equality of **every** one of 1,036 rows at the two width-16 windows starting at 635 and 7,355 (16,576 comparisons). For the next column the internal-move part uses only rows of smaller sum and the subtraction part only earlier columns. Induction therefore certifies the period 6,720 for all rows from 635. In a full certified period, exactly 113 classes pass all nonempty subset rows for \(E\). This repeats, rather than claims novelty for, the published \(E\) result.

Let \(R\subset\mathbb Z/6720\mathbb Z\) be those 113 classes. If \(x\ge1270\), both \(x\) and \(x/2\) are in the certified tails. Writing \(k=x/2\), necessity is
\[
 k\bmod6720\in R,\qquad 2k\bmod6720\in R.
\]
Their exact intersection has 60 classes of \(k\), equivalent to 60 classes \(x=2k\bmod 13440\), listed in [D5WindowAudit.log](D5WindowAudit.log). In particular the natural density of this **necessary sieve** is \(60/13440=1/224\); it is not a density or an existence assertion for actual extensions.

For \(32<x<1270\), the same two tests leave exactly ten candidates. Every one fails by an explicit \(N\)-subset with a legal opening to the \(P\)-position shown:
\[
\begin{array}{c|l|l}
x&A\ \text{such that }A\cup\{x\}\text{ is }N&\text{a winning move}\\\hline
256&1,4,16,32&256\mapsto255\\
320&1,4,16,32&32\mapsto31\\
384&1,2,4,8,32&32\mapsto31\\
448&1,4,16,32&448\mapsto432\\
512&1,2,4,16,32&32\mapsto28\\
704&1,2,4,8,32&8\mapsto7\\
832&1,2,4,8,32&832\mapsto800\\
896&1,2,4,8,32&896\mapsto864\\
960&1,2,16,32&960\mapsto958\\
1024&1,2,8,32&1024\mapsto1022
\end{array}
\]
[PrefixWitnessAudit.js](PrefixWitnessAudit.js) provides the complete position table up to column 1,024 in the 22,338-row closure. [PrefixWitnessVerify.js](PrefixWitnessVerify.js) independently verifies each advertised legal move and both the \(N\) parent and its \(P\) child by a memoized row query rather than a full column sweep. This also checks the lemma's use of genuinely losing children, rather than just inspecting a single line of play in a position whose status is unknown.

## 2. A reusable partial-residue rule that need not unfold the large lcm

Fix a modulus \(M\) that need not be divisible by the period of each child row. If \(f_B\) has certified eventual period \(q_B\), then over \(n\equiv r\pmod M\) the possible child phases are exactly the classes \(t\bmod q_B\) with \(t\equiv r\pmod{\gcd(M,q_B)}\). This is the two-modulus CRT. Thus a phase can be labeled "forced \(P\)" if the child row is \(1\) on the entire coset, "forced \(N\)" if it is \(0\) on the entire coset, and otherwise undetermined. These labels hold above an explicit threshold. Already partially certified child phases may also be used.

For an unresolved row \(A\), propagate only these forward implications:
1. A forced-\(P\) internal child at phase \(r\) makes \(f_A(r)\) forced \(N\).
2. A forced-\(P\) phase \(r-a\) for \(f_A\), \(a\in A\), makes phase \(r\) forced \(N\).
3. If all internal children at \(r\) and all subtraction predecessors \(r-a\) are forced \(N\), then phase \(r\) is forced \(P\).

Each application has a finite derivation from earlier established facts and an eventual threshold: along a subtraction edge add \(a\) to its predecessor's threshold and take the maximum of all relevant thresholds and \(\max A+1\). A phase is never inferred merely from a cycle of unknown premises. Every arithmetic progression has arbitrarily large representatives, so contradictory forced labels would indicate an erroneous premise or implementation. A queue makes at most one assignment to each previously unknown phase; nothing is inferred from a phase left unknown. This can certify an individual phase without constructing a full combined period.

The bounded exploratory [PhaseAudit.js](PhaseAudit.js) implements this rule and packs the fully certified child rows. In the closure of all sub-seeds of \(D\) of size at most four, 2,164 out of 3,241 rows obtained full period witnesses within the chosen limits; the projected queue determined a further 4,114,854 individual phases on the remaining rows. **No one of the 60 candidate tail classes was excluded by the tested projected conditions.** A targeted additional five-element sub-seed \(\{1,2,4,8,32\}\) also left all 60 classes undetermined for its row. The [phase trial log](PhaseAudit.log) records the finite observations and resource caps. Neither a timeout nor an unknown phase is an exclusion.

Thus no claim of eventual maximality of \(D\) or of an infinite construction follows from this stage.
