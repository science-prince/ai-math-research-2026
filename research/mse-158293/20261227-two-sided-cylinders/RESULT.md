# MSE 158293: two-sided cylinders, a seam obstruction, and a ternary limit measure

Status: unconditional finite congruence and telescoping theorems plus paper analysis. The fixed-seed weak convergence discussed below is a missing hypothesis, not a solved step. This is not an official proof.

## The two-sided arithmetic cylinder

Shift the given sequence by one, \(y=u+1\), and observe it whenever \(y\) is even. The half-value \(w=y/2\) has return map
\[
F(2t)=3t,\qquad F(4t+1)=9t+2,\qquad F(4t+3)=9t+7,
\]
starting from its first return \(w=2\). Label these branches S, L, H and assign costs \(c=(1,2,2)\), the numbers of original iterations. For any chronological label word \(w\) let \(d(w)\) be the sum of costs. There are least residues \(r_w<2^{d(w)}\) and \(s_w<3^{d(w)}\) such that the input progression is \(r_w+2^{d(w)}t\) and its matching output is \(s_w+3^{d(w)}t\) for nonnegative integer \(t\). Conversely every point in the latter progression has exactly one preimage following that word. The last label follows from output modulo 3 (S, L, H give 0, 2, 1), so words of a given length give disjoint output cells.

Extend an input word of cost \(d\) by a branch of cost \(c\). The next input requirement is one prescribed residue modulo \(2^c\) on \(s_w+3^dt\); since \(3^d\) is invertible there, \(t=t_0+2^c v\) with a unique \(t_0\). Substitution gives the new residues and affine slope. The modular inverse argument at arbitrary dyadic powers gives the exact simultaneous condition for a past word of cost \(d\) and a future word of cost \(e\) at a current value \(x\): **one residue class modulo \(3^d2^e\)**. A class \(z\bmod q\) occurs exactly \(\lfloor X/q\rfloor+1_{z<X\bmod q}\) times in \(0\le x<X\). These claims, including at arbitrary CRT powers, are kernel-checked in `TwoSided.lean`.

## The tempting sampling law is wrong as an orbit model

Let a current integer be uniform among \(0\le x<X\) that come from \(b\) applications of \(F\); examine its past \(b\) and next \(a\) labels. As \(X\to\infty\) for fixed \(a,b\), the joint law converges to independent product laws. Past weights are proportional to \(3^{-c}\), so they are \((3/5,1/5,1/5)\); future weights are \(2^{-c}\), i.e. \((1/2,1/4,1/4)\). The past normalizer is \(Z=(5/9)^b\). In detail each of \(3^{a+b}\) cells has count \(X3^{-d}2^{-e}+\epsilon\), \(|\epsilon|<1\); independently the conditioning population is \(XZ+\Delta\) with \(|\Delta|<3^b\) by summing only the past cells. Thus for \(XZ>3^b\) total variation error is at most
\[
\frac{3^{a+b}+3^b}{2(XZ-3^b)}.
\]
These are population counts, not properties of the fixed orbit. The natural-image sample gives incompatible limiting short fractions \(3/5\) and \(1/2\) on opposite sides of a stationary trajectory. Misusing the former as the orbit's short fraction would erroneously suggest odd density \(5/7\) rather than \(2/3\).

There is a strong finite obstruction to that misuse. On any binary short-label trace, let \(A_m(k)\) be the short fraction of its next \(m\) entries and \(B_m(k)=A_m(k+m)\). Let \(U_m(K)\) be the mean square of \(A_m(k)\) over \(0\le k<K\), and \(D_m(K)\) the mean square of \(A_m(k)-B_m(k)\). Because \(A_{2m}=(A_m+B_m)/2\),
\[
D_m(K)=4(U_m(K)-U_{2m}(K))+2(U_m^{\mathrm{shift}}(K)-U_m(K)).
\]
The last difference is at most \(m/K\), so
\[
\sum_{j<J}D_{2^j m}(K)\le 4U_m(K)+\frac{2m(2^J-1)}{K}
                        \le 4+\frac{2m(2^J-1)}{K}.
\]
`Seam.lean` proves the exact integer-scaled energy identity and telescope. For any stationary path law the expected adjacent-window squared differences over dyadic scales sum to at most 4, so the probability of a gap at least \(1/20\) vanishes along increasing dyadic scales by Markov's inequality. The natural-image product law gives probability at least \(1-4\exp(-m/800)\) for such a gap (Hoeffding at ±1/40 for short frequencies centered at 3/5 and 1/2). Hence total variation distance from the natural-image reference tends to 1 for every stationary path law on these growing dyadic windows. This does not disprove the canonical **future** reference on the fixed orbit. It prevents treating the orbit as a typical uniform integer in a high iterate image on both sides of the seam.

## The actual 3-adic target

In \(\mathbb Z_3\), use the **actual** return branches, extending each affine formula to all 3-adic integers:
\[
\Psi_S(z)=3z/2,\qquad\Psi_L(z)=9z/4-1/4,\qquad\Psi_H(z)=9z/4+1/4.
\]
These are \(\Psi_b(z)=3^{c_b}(z-a_b)/2^{c_b}+s_b\) with the least *input* residues \(a=(0,1,3)\) and least *output* residues \(s=(0,2,7)\). Division by powers of 2 is valid in \(\mathbb Z_3\). Their single-step images are \(s_b+3^{c_b}\mathbb Z_3\), but their affine maps cannot be replaced by \(z\mapsto3^{c_b}z+s_b\) at deeper levels: the factors \(2^{-c_b}\) matter for composition. Reading past words newest first gives the corresponding ordered composition of the actual \(\Psi_b\)'s. The resulting images agree with the finite output residues \(s_w+3^{d(w)}\mathbb Z_3\) above. Their unions nest to a compact fractal \(\mathcal K\), and every \(F^n(2)\) lies within 3-adic distance \(3^{-d_n}\) of \(\mathcal K\), where \(d_n\ge n\) is its total return time. No limiting distribution is assumed.

The dimension is \(D=\log_3 2\), and with Hausdorff costs measured using diameter, \(\mathcal H^D(\mathcal K)=1\). Indeed \(\sum_b 3^{-Dc_b}=1\), so the recursive weights give a probability \(\mu\) with mass \(2^{-d}\) for each cylinder of cost \(d\). Every ball of radius \(3^{-k}\) meeting \(\mathcal K\) intersects it in a whole prefix cylinder of cost \(k\) or \(k+1\): read the forced label from its first available ternary digit, and short/long labels consume one/two digits. Its mass is between \(3^{-Dk}/2\) and \(3^{-Dk}\). Any set of positive diameter \(3^{-k}\) is contained in such a ball, so small covers of \(\mathcal K\) have \(D\)-cost at least 1. Covers by all same-depth cylinders have cost at most 1. The argument applied to each cylinder yields Hausdorff measure \(2^{-d}\), hence \(\mu\) is the normalized Hausdorff measure. The natural-image past weights are not those of \(\mu\).

The strong histogram target R1.H2, using the equivalence to fixed-return dyadic normality already proved in [personal #242](https://github.com/science-prince/ai-math-research-2026/pull/242), is **equivalent** to weak convergence of the empirical 3-adic return values of the fixed seed to \(\mu\). Under H2 each finite future cylinder has probability \(2^{-d}\); shifting its sample window by \(b\) gives the same limiting probability for the past depth-\(b\) cylinder (at most \(2b\) endpoints are affected). Conversely the clopen ternary cylinders recover all finite past words; the same shift recovers the future word laws. Input cylinders refine every fixed dyadic partition after enough depth, and thus recover return dyadic normality. For the forward implication, ternary cylinder tests suffice for weak convergence: outside the first \(k\) visits the depth-\(k\) cells all meet the fractal and have radii at most \(3^{-k}\). This does not establish the empirical weak convergence.

Optional entropy interpretation (paper only): for a stationary ergodic branch process with single-label law \(p\), entropy rate \(h\) and mean cost \(\bar c\), typical past cylinder widths and masses have exponents \(-\bar c\log3\) and \(-h\) by the ergodic and Shannon–McMillan theorems. Cover those typical points with cylinders to see that the return-value law has Hausdorff dimension at most \(h/(\bar c\log3)\). The deficit is
\[
\bar c\log 2-h=D_{\mathrm{KL}}(p\Vert(1/2,1/4,1/4))+H(p)-h.
\]
Equality in the dimension bound \(D\) can hold only for the canonical iid branch law. This statistical criterion gives no a priori lower dimension for the fixed-seed empirical distribution.

## Validation and distinction from personal archives

- `TwoSided.lean`: 17,209 bytes, SHA-256 `a1d2204c810234f643e7c2a513284a87c621caf4e8dc58c7b74227791d0391d4`. Actual Lean 4.33.1, strict EXIT 0, 27/27 audited declarations standard-only, 10.306 s, peak 1,634,948 KiB.
- `Seam.lean`: 3,928 bytes, SHA-256 `96298dc41219362ae6b1ed617fb19c49365e8493de5681d3c1aedcaf1b0fc634`. Actual Lean 4.33.1, strict EXIT 0, 8/8 audits standard-only, 2.864 s, peak 1,601,696 KiB. Both sources streamed to the native compiler because the worker is read-only; no compiled output file at this stage.
- `two-sided-replay.py`: 29,523 exact word/cylinder instances through branch depth 8; replay trace SHA-256 `f0db1f786ba2d7497eb9c83175f8bc6f0e01f4f977f0b0a26e98fa6a123ed4b7`. At past/future depth 4 and cutoff \(10^8+3\), exact joint TV difference from the limiting product law is about 0.000121578 (certified elementary upper bound 0.000348628). At independent reference seam size 512, exact gap ≥1/20 probability rounds to 0.947502. These are synthetic population/reference checks, not fixed-seed observations.
- Source: [MSE 158293](https://math.stackexchange.com/questions/158293/density-of-odd-numbers-in-a-sequence-relating-base-2-and-base-3-expansion), [registered target](https://lefttosolve.com/p/mse-158293). [#242](https://github.com/science-prince/ai-math-research-2026/pull/242) already obtains dyadic-normality equivalence and one-sided binary cylinders. [#302](https://github.com/science-prince/ai-math-research-2026/pull/302) has fixed-orbit residue facts and a one-trace correlation analysis. The new items are the exact **two-sided** mixed residue/count distribution, the seam obstruction showing why that generic reference cannot be naively transferred, and the 3-adic geometry and canonical measure giving a new reformulation of the older strong target. The total variation, Hausdorff measure, and weak-convergence arguments are paper theorems, not claims of Lean coverage.

Root independent strict replay: TwoSided 27/27 EXIT0 15.0338 s and Seam 8/8 EXIT0 3.6389 s, standard-only; exact receipts. Root also ran exact finite replay EXIT0, byte-for-byte matched agent output (SHA256 5addb5ad1fdd8a282d2e114cc50a54370ead72dbbcb42c1558c84e8a593a8f87). The paper measure/asymptotic interpretation is not a formal proof of fixed-seed H2.

Erratum (2026-12-27): The paper's single-level residue representative has been distinguished from the actual affine return map used across levels. The earlier representative formula does not compose correctly; e.g. the S-then-L output is 20 mod 27, not 2 mod 27. Lean sources, exact cylinder replay, their hashes and the reported audits are unchanged. This correction is not an additional research stage.
