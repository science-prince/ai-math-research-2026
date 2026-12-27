# MSE 158293: exact adjacent-orbit sticking, and the lower tail of real shadow gaps

Status: a rigorous uniform-seed gap theorem and exact finite diagnostics for the actual original seed. Neither this theorem nor the diagnostics prove odd density \(2/3\), either candidate R3 condition, or the official dyadic-normality step.

## 1. Exact first-split criterion and two-state difference computation

As in the [original problem](https://math.stackexchange.com/questions/158293/density-of-odd-numbers-in-a-sequence-relating-base-2-and-base-3-expansion) and [registered target](https://lefttosolve.com/p/mse-158293), set \(y=u+1\) and \(T(y)=\lfloor(3y+1_{y\bmod4=1})/2\rfloor\). This is multiplication by \(\beta=3/2\) with nearest-even ties. Until initially adjacent lower/higher seeds \(x,x+1\) first split, they remain one unit apart. Once they split, the gap in integer values cannot return to one because \(T\) is strictly increasing on integers. A single step preserves adjacency iff \(x\bmod4\in\{1,2\}\).

Put \(A(x)=5x+2\) for even \(x\), \(A(x)=5x+3\) for odd \(x\). Preserving adjacency for one step means \(4\mid A(x)\); on that step \(2A(T(x))=3A(x)\). Thus for every nonnegative integer \(x\) the number of successive first steps preserving adjacency is **exactly**
\[
R(x)=v_2(A(x))-1.
\]
In particular the gap is still one after \(n\) iterations iff \(2^{n+1}\mid A(x)\). This applies to the actual shifted orbit, but says nothing by itself about the asymptotic distribution of this valuation along that orbit.

More generally, let \(D_n=T^n(x+d)-T^n(x)\) and \(p_n=T^n(x)\bmod2\). If the unknown next lifted residue is \(r\in\{p_n,p_n+2\}\), then
\[
(p_{n+1},D_{n+1})=\big(T(r)\bmod2,\ T(r+D_n)-T(r)\big).
\]
Every one of these next-bit choices is genuinely realizable, independently of prior finite choices, by the exact identity
\(T^n(x+2^{n+1}t)=T^n(x)+2\cdot 3^n t\).
In particular adding one such stride flips exactly the required modulo-4 bit of \(T^n(x)\), without changing the preceding path. The \(2^{n+1}\) initial residues give precisely all paths, counting initial parity and subsequent bit choices with multiplicity. This supplies a two-state-by-gap transfer with exact count; the mean of its two next gaps is \((3/2)D_n\). Each transition is monotone in \(D_n\) at fixed lower parity and next bit, so keeping only per-parity minima/maxima gives exact extrema at every finite depth in a linear number of arithmetic operations. The kernel-checked arithmetic and reachability are in `Adjacent.lean`.

## 2. A continuous gap law with genuine log-periodicity

Write \(e(z)=2T(z)-3z\) and
\[
\delta(z)=\frac13\sum_{i\ge0}(2/3)^i e(T^i(z)),\qquad
G(x)=1+\delta(x+1)-\delta(x).
\]
Both extend continuously to \(\mathbb Z_2\) by uniform convergence, because each term depends on finitely many binary digits. On ordinary integers \(G(x)=\Theta(x+1)-\Theta(x)\), where \(\Theta(x)=\lim_{n\to\infty}(2/3)^nT^n(x)\). The exact finite gap identity is \(G(x)=(2/3)^n\{D_n+\delta(T^n(x+1))-\delta(T^n(x))\}\).
Write \(G_0\) for its distribution at a split residue \(x\bmod4=0\) or 3, with the unobserved digits Haar uniform. For either split residue the next lower endpoint is Haar uniform over even 2-adics (affine map \(6t+0\) or \(6t+4\)) and the gap is 2. For any even lower endpoint \(z\), the two endpoints \(z,z+2\) have residues 0 and 2 modulo 4 in some order, so their shadow displacements are bounded by \(4/15\) and \(2/5\), respectively. Consequently
\[
8/9\le G_0\le 16/9.
\]
The bounds for \(\delta\) follow from the rounding errors being at most 1 in magnitude with no adjacent nonzero ones, giving \(3/5\) everywhere, \(2/5\) at an even seed, and \(4/15\) after an extra forced-zero step.

For Haar-uniform \(x\), \(R\) is exactly geometric with probabilities \(2^{-n-1}\), \(n\ge0\): at either initial parity, \(R=n\) selects one residue class modulo \(2^{n+2}\) inside that parity. On each class \(T^n\) maps the unconstrained higher bits onto Haar-uniform higher bits in a split residue, since it changes the progression stride \(2^{n+2}\) to \(4\cdot3^n\). Both split residues induce the same \(G_0\) law. Thus \(R\) and the normalized split gap are independent, yielding the exact scale mixture \(G\overset d=(2/3)^R G_0\). For its CDF \(F\),
\[
F(t)=\tfrac12 F(\beta t)\quad(0<t<8/9),\qquad F(t)\asymp t^\alpha,\quad
\alpha=\log(2)/\log(3/2).
\]
This law also predicts the individual left or right gap marginal in the canonical stationary model: conditional on either starting parity, \(R\) has the same law and \(G_0\) has the same law. It does **not** predict the same two-gap joint law when the marginal parity weights are changed.

The normalized tail is not constant, even arbitrarily near zero. The error in replacing \(G\) by \((2/3)^nD_n\) is at most \((6/5)(2/3)^n\). Across the exact \(2^{13}=8192\) depth-12 paths, **1,168** have \(D_{12}\le63\), which implies \(G\le1/2\); **1,752** have \(D_{12}\le85\), a necessary condition for \(G\le13/20\). Thus \(F(13/20)\le (3/2)F(1/2)\), while a pure power would have ratio \((13/10)^\alpha>3/2\). The strict inequality uses \(\alpha>5/3\) (because \(3^5<2^8\)) and \(13^5 2^3>10^5 3^3\). By scaling both thresholds by arbitrary powers of \(2/3\), nonconstancy repeats arbitrarily close to zero. A second, stronger depth-15 replay gives \(9544/65536\le F(1/2)\) and \(F(13/20)\le13968/65536\), with \(2\cdot13968<3\cdot9544\). The independent exact bit-tree and scalar-residue methods agree for 131,070 such depth-0-through-15 controls.

The law is nonatomic. A quantitative reason is available without a density theorem. For any initial gap \(d>0\) and fixed starting parity, the finite approximant \(M_n=\beta^{-n}D_n\) is a martingale under fair successive lifts, by the exact next-gap mean above. Its terminal error has radius \(1.2\beta^{-n}\). Call a node noisy if its two next gap integers differ. At a noisy node at depth \(n\) the child means differ by at least \(\beta^{-(n+1)}\), so one child mean is at least \(\beta^{-(n+1)}/2\) from any prescribed target \(t\). Over five additional bits some descendant's mean is at least that far on the same side (the mean of the descendants equals that child's mean); the remaining error is at most \(1.2\beta^{-(n+6)}<\beta^{-(n+1)}/4\). Thus an entire depth-\(n+6\) cylinder, of relative mass at least \(1/64\), avoids the target interval of radius \(\beta^{-(n+1)}/4\). Between noisy nodes the positive integer gap multiplies deterministically by \(3/2\), so a quiet interval starting at depth \(n\) lasts no more than \(\log_2 D_n\le \gamma n+\log_2(d+2)\), with \(\gamma=\log_2(3/2)\). Take successive deterministic depth deadlines \(n_{k+1}=n_k+\lceil\log_2((d+2)\beta^{n_k})\rceil+7\). Every still-eligible cylinder loses at least \(1/64\) of its mass in one deadline interval, by partitioning at the first noisy node. By depth \(N\) there are at least \(\log_{1+\gamma}N-O_d(1)\) deadlines. Therefore for target-interval radius \(r\) the maximal probability is \(O_d((\log(1/r))^{-\eta})\) for \(\eta=-\log(63/64)/\log(1+\gamma)>0\). In particular \(F\) is continuous; sampling uniformly among ordinary \(0\le x<X\) yields this Haar CDF uniformly in the threshold, by first approximating the gap with \(n\) dyadic digits and then letting \(n\) grow. The ordinary-seed sampling is not the same as sampling times along the fixed orbit.

One further deterministic corollary is \(\min_{0\le x<X}G(x)\asymp X^{-\gamma}\). The lower bound follows from \(R(x)\le\log_2(5X+3)-1\); for the upper bound take the least nonnegative even solution of \(5x+2\equiv0\bmod 2^{\lfloor\log_2 X\rfloor}\). By monotone transfer, independent exact 100-step rational enclosures put the split-gap infimum near \(0.9982698659428562\) and supremum near \(1.6683706123542055\) (bounds, not closed-form endpoints).

## 3. True fixed-seed finite evidence

For each \(0\le j<10^7\) of the original trajectory, the left and right retention lengths were computed from the exact signed rounding trace, and compared with the direct valuations at \(y_j-1\) and \(y_j\) for the first 20,000 terms. Right retention continues at an index when its error is \(+1\), or when its error is 0 and the next error nonzero. Left retention uses the same test with \(-1\) instead of \(+1\). This is just the modulo-4 first-split criterion. The left maximum is 20, first at index 2,783,577; the right maximum is 23, uniquely at index 5,273,465. The corresponding lengths are **not** consecutive original odd-run lengths. The two channel SHA-256 is `f0345b0f973eaa1056e004361dcd34300282a36c90ce9c370b69ed8d7405b583`. Original signed prefix SHA still matches both earlier replays, `29541ba229c26d8ce9b33216d44bf5f82302af93bb00cd117e1fe65635082119`.

A right or left gap with \(R\le21\) exceeds any \(R=23\) gap by the universal \(G_0\) bounds (since \(\beta^2>2\)). The only two remaining candidates are right gaps at 5,273,465 and 5,273,466 (0-based), with \(R=23,22\). Independent rational 72-step bounds, compiled from the corresponding exact low residues, enclose these in \([0.0001299578761893513,0.0001299578766924354]\) and \([0.0001949368144097979,0.0001949368149128821]\) respectively, with exact rational endpoints in the log. Hence the first one is the **unique** smallest real shadow gap among the two sides of the first ten million actual terms. These computations do not imply any limiting proportion on the fixed orbit.

## 4. Verification and relation to prior work

- `Adjacent.lean` 10,690 B, SHA-256 `82e9feeaf35a0ef44aee2b94f0860383bde8a606817a31f98b3bd36cb40ca446`: pinned Lean 4.33.1 strict native EXIT 0, 24/24 standard-only audits, 12.029 s, peak 1,656,364 KiB. This is the exact adjacency, arithmetic transfer and all-path reachability core; no claim of Lean formalization of Haar, real convergence or log-periodicity.
- `adjacent-histogram.py` 1,997 B, SHA-256 `ec009b305e434414abeda4a70d274ecb49ce4a6c251abfdede46d6ccc548a312`: exact state-count and direct replay, histogram SHA-256 `c57820c5d780bc45342ac97966f7f5cd26437f62d3e805a3375c14ac596d9b13`; see matching log.
- `adjacent-fixed-orbit.py` 4,826 B, SHA-256 `2437c27e2c0b1d176376ca56ba1178c29f24fb1d359694a5a5ff978a3e2e0a3c`: actual fixed trajectory, 20,000 independent big-integer valuation controls and exact 72-step probes; exit 0, about 29 seconds single CPU plus final probes on this run.
- [Personal #302's shadow analysis](https://github.com/science-prince/ai-math-research-2026/pull/302) already contains pointwise displacement bounds, the relation for extreme individual signed words, and an exact 200k-term replay. We use its sharp elementary displacement bounds, crediting that prior result. The new claims here are the **neighbor-pair** exact splitting criterion and gap-state reachability, the Haar gap distribution with nonconstant log-periodicity, and the strict fixed-seed finite gap minimizer. Changes are not counted as distinct original solutions.

- Superseding all 24 Adjacent.lean audits, `AdjacentCertificates.lean` also proves the exact two depth-12 count inequalities used for log-periodicity (via verified full/empty subtree pruning, with 183 small explicit count certificates) and the rational-base integer comparisons. 34,393 B, SHA-256 `40acc790dba773f190ceff1e0ac8177c1e0e66937e665ee1eaca21e62a15b745`; strict native Lean 4.33.1 actual EXIT 0, 31/31 audited declarations standard-only, 20.157 s, peak 1,694,792 KiB. The Haar-law step using these counts remains paper mathematics. The 24 earlier audits are included and should not be double-counted.

## Independent main-agent replication
Lean strict `--trust=0 -DwarningAsError=true` verified all31 names, EXIT0 in 24.7346s, source hash unchanged; standard axioms only. Independent repeat of both exact numeric scripts matched all histogram and signed/gap trace hashes, 131,070 scalar paths and 20,000 direct fixed-orbit valuation controls, exact 72-step minimum bounds. This is a separate verified research scope, not the registered original proof.
