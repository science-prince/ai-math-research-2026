# A392406: sharp detection time and lag

For every integer seed length \(n\ge20\), the maximum number of appends before a permanently constant continuation can be detected by the OEIS rule is \(4n-24\), with the indexing convention below. Equality holds exactly when the chronological run lengths are \((2,1,1,1,n-6,1)\) and the last integer is 6. Earlier symbols may be arbitrary, subject to these run boundaries. For \(n\ge5\), the maximum gap between detection and the first symbol of the final constant run is \(n-1\), attained exactly by a different shape \((1,n-1)\) with last integer different from 3.

The onset maximum \(a(n)=3n-18\) for \(n\ge20\) and its maximizers were proved in [personal PR #178](https://github.com/science-prince/ai-math-research-2026/pull/178). That archive explicitly excludes detection time from its duration. The [official proof #300446](https://github.com/lefttosolve2/open-math-agents/pull/300446) establishes termination via bounded successful epochs. We use its local shape lemmas with weights, not a new proof of the registered termination target. The new extremal results concern detection and lag.

## Definitions and the one-step representation

For a current raw word of length at least two write \(V\) for its positive run lengths, oldest first, \(z\) for its last raw symbol, \(f\) for run-length encoding, \(r(W)\) for the number of iterations of \(f\) taking a nonempty word \(W\) to a singleton, and \(c(V)=1+r(V)\). The new symbol is \(c(V)\). Concatenate with a dot, and let \(BW\) bump just the final entry. The state update is
\[
 (V,z)\mapsto
 \begin{cases}(BV,z),&z=c(V),\\(V\cdot1,c(V)),&z\ne c(V).\end{cases}
\]
A state is ready when \(z=c(V)\) and \(V\) is a singleton or its final length is strictly greater than its penultimate length. Then appending the next term would fulfill the OEIS source stopping criterion. The detection index \(D\) is the number of appends to the first ready state; it does **not** charge the additional confirmation append. For singleton seeds perform the first append (zero) before testing readiness. The onset index \(A\) counts the first symbol of the final constant tail, or zero if all added symbols equal the last seed symbol. In an orbit reaching a ready state, it is the last index on which a newly appended raw symbol changes, or zero if none changes.

For nonempty \(P\), \(f(P\cdot x)=f(P)\cdot1\) except at \(x=\operatorname{last}P\), when it is \(Bf(P)\). Thus \(r(P\cdot x)\) is constant away from this one exceptional value. A ready state has constant continuation: a singleton run stays a singleton, or the growing final length has already passed the exception. A nontrivial \(f\)-iteration reduces length after at most two steps (if no entries merge the first output is all ones), so twice the input length is sufficient fuel to compute rank.

## Weighted epochs

An active state has \(z\ne c(V)\), at least two entries in \(V\), and final length \(d\ge2\). Put \(T=f(V)\). Its cost is \(2+r(T)\); after \(j\) successive moves creating singleton runs the cost is \(2+r(T\cdot j)\). Index the initial cost by 0. The first \(j\) for which the costs at \(j-1,j\) agree lies in \(\{1,2,3,4\}\), by the one exceptional entry property for \(j\ge1\). Direct substitution gives:

- \(j=1\): the hold at length 1 grows the new run to \(d\). If \(r(BT)\ne r(T)\), the next active state occurs after \(d\) steps, with new second-level word \(BT\) and the same last length \(d\). Call this success I. If equal, one more bump reaches ready, in \(d+1\) steps.
- \(j=2\): after the two singleton moves bump the last run to 2. The total time is 3. At that point it is either ready or a success II, next second-level word \(T\cdot1\cdot1\), last length 2.
- \(j=3\): similarly the total time is 4, either ready or a success III, next \(T\cdot2\cdot1\), last length 2. This case requires \(\operatorname{last}T=1\).
- \(j=4\): similarly the time is 5, either ready or a success IV, next \(T\cdot3\cdot1\), last length 2. This case requires \(\operatorname{last}T=2\).

These successes are the [four published Edge cases](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a392406.lean#L133-L148). After the first non-I success, all subsequent last lengths at active states are 2; at that scale the terminal epoch costs at most 5.

**Short-path time bound.** If the first two costs differ, so the initial epoch is not a large hold, the full time to ready is at most 21, irrespective of initial \(d\). Here are the needed weighted consequences of the published local shape lemmas (published words are newest-first). A path can end at any point.
- IV has no successful successor by *four_stop*, weight 5.
- After III the only possible success is I by *long_after* and the new final entry being 1. After III,I the alternatives are I, II, IV. After III,I,I the final two entries are \(2,3\) and the encoding ends in 1. I is ruled out by *one_shape*, III/IV by final entry 3. II there, by *single_stop*, allows at most one more I. After III,I,II no further edge is possible by *double_track* and *long_three_bar*; III,I,IV stops by *four_stop*. Thus any path beginning III weighs at most \(4+2+2+3+2=13\).
- Consider II on a word whose final entry was 1. By *spacing* the next word cannot take II or III, and its last entry 1 rules out IV. A possible I changes its final entries to \(1,2\), with encoding ending in 1. It allows only II (with at most one following I by *single_stop*) or IV. Cumulative weight is at most \(3+2+\max(3+2,5)=10\). If the initial word did not end in 1, its encoding ends in 1 or 2 by *two_tail*. With encoding ending in 1, *single_stop* allows at most one I; with encoding ending in 2, *double_track* removes I and II, and the new word ends in 1 so only III is possible. Hence the initial II has total path weight at most \(3+13=16\).

Thus a non-I first success gives successful weight at most 16, plus at most 5 to detect, or a non-I terminal initial epoch of length at most 5. The related onset bound is 20 because in any small-length terminal epoch the final symbol first occurs in at most 4 steps. We use the detection bound 21 below.

**Long-path time bound.** There are at most two consecutive I successes while retaining \(d\). For a first spike from \(T=Q\cdot a\) to \(BT\), \(Q\) is nonempty and its final entry must be \(a\) or \(a+1\). A second spike forces \(\operatorname{last}Q=a+1\). The state after two I steps is \(Q\cdot(a+2)\), from which another bump cannot cause a spike. If \(a\ge2\), both \(T\) and \(Q\cdot(a+2)\) have the same encoding, and appending 1 to either also gives the same encoding. Thus the next epoch is a terminal long hold, taking \(d+1\); the total is \(3d+1\). If \(a=1\), the state after two successes has final entry 3, penultimate entry 2, encoding ending 1. It either has the terminal long hold, or a short route with at most II then I by *single_stop*, followed by ready. The short route costs at most \(3+2+5=10\). Thus after two I steps, the total starting from the initial active state is bounded by \(\max(3d+1,2d+10)\) if \(a=1\). When at most one I succeeds at the start, the bound is \(\max(2d+1,d+21)\). In particular every active state takes at most \(\max(3d+1,2d+21)\) steps, without any assumption on the preceding history.

## Maximum detection index

We eliminate each initial case except the sharp one for \(n\ge20\).

1. **Nonmatching with a singleton run or a last length of 1.** A singleton run of length \(n>1\) moves to \((n,1)\), and its new score 3 differs from the prior score 1. Starting nonmatching with last length 1, appending successive singleton runs bumps the last entry of \(T=f(V)\) by successive amounts. The rank as a function of that entry has at most one exception, so equality of adjacent scores occurs within three moves. One further bump reaches ready or active with last length 2. Including the possible initial singleton step, the total is at most \(5+\max(7,25)=30\).
2. **Nonmatching and active.** For at most one initial I, use \(\max(2d+1,d+21)\) with \(d\le n-1\). Both terms are strictly below \(4n-24\). For two I, if \(a\ge2\), the last \(a\) entries of \(V\) have the same value \(d\). Then \(2d\le n\), so \(3d+1<4n-24\). If \(a=1\), the preceding group in \(V\) has two entries, so \(d+2\le n\) and both \(3d+1\) and \(2d+10\) are strictly below \(4n-24\).
3. **Matching and ready** gives \(D=0\). If matching with final and penultimate lengths equal to \(b\), a bump to \(b+1\) gives ready or active. Since \(2b\le n\), \(\max(3b+5,2b+24)<4n-24\).
4. **Matching with run lengths \(P\cdot d\), \(b=\operatorname{last}P>d\).** Wait \(b-d\) steps. If the score at the new length \(b\) is unchanged, one more step gives ready. Otherwise the active first-level word is \(P\cdot b\), last length \(b\), second-level word \(T=Bf(P)\) ending in \(a\ge2\). With no initial I success, \(D\le\max(2b-d+1,b-d+21)\), strictly below \(4n-24\) since \(b+d\le n\). With exactly one I success, \(D\le\max(3b-d+1,2b-d+21)\). Now \(b+4\le n\): the final group in \(P\) consists of \(a-1\) copies of \(b\), and the preceding group has at least \(a\) entries by the spike condition. If \(a\ge3\) this suffices. At \(a=2\), a preceding group of three already suffices; if it has two and no earlier group, \(T=(2,2)\) has rank 1 but \(T\cdot1\) has rank 3, so no I. With an earlier group the bound follows. Thus \(D<4n-24\) for exactly one initial I as well.

It remains to treat an initial wait from \(d<b\) followed by two I successes. The time is \((b-d)+3b+1=4b-d+1\). With \(T=Q\cdot a\) we have \(\operatorname{last}Q=a+1\) and \(a\ge2\). \(Q\) cannot be a singleton: the second I source \((a+1,a+1)\) would have rank 1 while appending 1 gives rank 3. Hence \(P\) has \(a-1\) terminal copies of \(b\), immediately preceded by \(a+1\) copies of some \(x\ne b\), immediately preceded by a nonempty group with length value \(y\ne x\). Thus
\[
n-b\ge(a-2)b+(a+1)x+y+d\ge5+d.
\]
The latter uses \(y\ge2\) when \(x=1\), and is stronger when \(x\ge2\). We conclude \(4b-d+1\le4n-24\). Equality requires \(d=1\), \(n=b+6\), \(a=2,x=1,y=2\), and just one entry in the \(y\)-group with no earlier entries. This gives exactly the claimed run shape.

For \(b>1\), direct encodings give the following exact scores. The first raw symbol at the start of phase 1 is matching and equals 6.

| Run lengths before newest run length \(j\) | \(c\) for \(1\le j<b\) | \(c\) for \(j=b\) |
| --- | ---: | ---: |
| \((2,1,1,1,b)\) | 6 | 4 |
| \((2,1,1,1,b,b)\) | 4 | 5 |
| \((2,1,1,1,b,b,b)\) | 5 | 4 |
| \((2,1,1,1,b,b,b,b)\) | 4 | 4 |

In the final row \(c=4\) also for all \(j>b\). Thus the extension stream is \(6^{b-1}4^b5^b4^\infty\), where exponents count repeats. It has \(A=3b\) and \(D=4b\). In particular the lower bound is attained at \(b=n-6\).

The finite replay independently exhausts \(n=2,\ldots,19\). Combining that finite table with the paper theorem gives detection maxima \(7,6,6,8,10\) for \(n=1,\ldots,5\) and \(\max(2n+2,4n-24)\) for all \(n\ge6\). These initial values are a computer-checked supplement, not part of the analytic large-\(n\) upper bound.

## Maximum lag

If \(A>0\), at index \(A\) the final constant raw symbol starts a run of length 1, with predecessor run length \(B\). Since all subsequent symbols are identical to it, \(D-A=B\) exactly: reaching readiness means growing this run to \(B+1\). Prior to an active state the only potentially large last lengths are an initially nonmatching \(d\), a bump from equal lengths \(b,b\) to last length \(b+1\), or a wait from \(d<b\) to \(b\). A nonmatching atom has length \(n\), but its first repeat fails (score 1 then 3), so that \(n\) cannot be the terminal predecessor. Active states can copy the large length only by I. A non-I successful step leaves last length 2, while a non-I terminal step has penultimate length 1 at onset. Small-length initial moves and holds likewise cannot create a terminal predecessor larger than 2. Therefore \(B\le n-1\) for \(n\ge5\).

An initial bump from \(b\) to \(b+1\) cannot tie \(n-1\) because \(2b\le n\). Equality after an initial wait would require \(b=n-1,d=1\) and no earlier lengths. But \((b,1)\) has score 3, which changes to 2 at \((b,b)\); the resulting \(T=(2)\) has rank 0 and \(T\cdot1\) rank 2, so no long hold can copy this \(b\). The resulting terminal predecessor is smaller. If \(A=0\), then \(D=0\), \(D=1\) for an unchanged tied initial run, or \(D=b-d+1\) for a hold with \(d<b\) and no later change. Again equality forces \((b,1)\), excluded by its score change.

Consequently only an initially nonmatching \((1,d)\), \(d=n-1\), can attain the lag bound. Its score is 3, hence the last integer must be different from 3. The score of \((1,d,j)\) is 3 for \(j<d\) and 4 at \(j=d\); that of \((1,d,d,j)\) is 4 for every \(j\ge1\). Thus the stream is \(3^d4^\infty\), with \(A=d+1=n,\ D=2d+1=2n-1\), and \(D-A=n-1\). For the detection-maximizing shape the lag is instead \(n-6\).

## Verification boundary

The parameterized score profiles, step and wait arithmetic, bounding inequalities, weighted path lists, and finite onset-corroboration samples are standalone Lean checks. The full structural extremal proof above is a paper deduction from the published local lemmas, not an end-to-end Lean result. Earlier onset findings are credited, not counted anew. No official resubmission or verdict is claimed.
