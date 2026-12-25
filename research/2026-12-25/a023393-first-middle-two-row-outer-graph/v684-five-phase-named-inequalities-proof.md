# V684: named geometric inequalities for residual adjacent-slot charts

Read this as a consequence of V677 and V683. All inequalities are necessary, use the actual projective phase intervals (both same-sign and opposite-sign pair distances), and hold for both relevant shapes 14 and 17. They do not imply that the 21 surviving box incidences are empty without exact radius-specific certification.

Use H,C,A,B,D for high/medium phase order, with A,B in adjacent outer slots, low a between them, and low b either before C (offset 0) or after D (offset 4). Let η(u,v) be the angular lower bound between their radii, γ_u=η(u,R) and δ=η(R,R), P=π. The earlier/later pair difference is always in [η,P−η]; using just the lower end would miss the opposite-sign constraint.

**Seam-independent quadrangles.** If b is earlier, θ_A+η(A,a)≤θ_a≤θ_b+P−η(a,b)≤θ_C−η(b,C)+P−η(a,b). If b is later, θ_A+η(A,a)+η(a,b)≤θ_b≤θ_C+P−η(b,C). In either case θ_A−θ_C≤P−η(A,a)−η(a,b)−η(b,C). Meanwhile θ_A−θ_C≥η(C,A) directly or ≥γ_C+γ_A+δ from the V677 C→A arrow. Thus both versions of the left quadrangle inequality hold:

`η(A,a)+η(a,b)+η(b,C)+max(η(C,A),γ_C+γ_A+δ) ≤ P.`

Similarly if b is earlier, θ_D−P+η(b,D)+η(a,b)≤θ_a≤θ_B−η(a,B). If b is later, θ_D+η(b,D)≤θ_b≤θ_a+P−η(a,b)≤θ_B−η(a,B)+P−η(a,b). Both yield θ_D−θ_B≤P−η(a,B)−η(a,b)−η(b,D), while B→D gives at least either η(B,D) or γ_B+γ_D+δ. This proves the right quadrangle with A,C replaced by B,D. A max here denotes two independently available necessary inequalities, not a pointwise-max concavity assertion.

**Seam-dependent half-window.** In offset 0, θ_B−θ_H≥η(H,b)+η(a,b)+η(a,B). The V677 B→H arrow bounds θ_B−θ_H≤P−γ_B−γ_H−2δ; via D it bounds it above by P−γ_B−γ_H−δ−2γ_D. In offset 4, θ_H+P−θ_A≥η(H,b)+η(a,b)+η(a,A), while H→A gives θ_A−θ_H≥γ_H+γ_A+2δ or via C at least γ_H+γ_A+δ+2γ_C. (Equivalently θ_A≤θ_H+P−the low angle sum.) Thus in offset 0 the two forms combine as

`η(H,b)+η(a,b)+η(a,B)+γ_B+γ_H+δ+max(δ,2γ_D) ≤ P`.

For offset 4 replace B,D by A,C. The term η(H,b)=0 on all the present middle boxes since their radial difference exceeds 2, but retaining it in the formula makes the derivation explicit.

**Adjacent central window.** V677 gives θ_B−θ_A≤P−γ_A−γ_B−K, with K the maximum of the five terms 5δ, 2γ_H+4δ, 2γ_H+2γ_C+3δ, 2γ_H+2γ_D+3δ, and 2γ_H+2γ_C+2γ_D+2δ. The same separation is at least either η(A,B) or η(A,a)+η(a,B). This produces ten forms by matching each lower separation to each available upper bound (two times five).

The portfolio has sixteen concrete inequalities in each mode: two left, two right, two appropriate half-window, and ten central. Each has only nonnegative angular coefficients and a single subtraction of P. Consequently each independently gives a separately concave lower-score surrogate when using only fixed stable angle/flat representations as in V664. A common nonnegative weighted pair can likewise be verified by exact full corners; there is no hidden search over arbitrary proof recipes. If this small portfolio finds nothing, it does not disprove the usefulness of the exact projection.
