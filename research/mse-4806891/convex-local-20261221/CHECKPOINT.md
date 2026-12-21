# `mse-4806891` private checkpoint: exact scope, kite case, local valuation classification

The original existential question is **not solved**. This contains (i) a scope audit, (ii) an independent short proof of the previously known midline/kite impossibility, and (iii) a distinct, sharp local classification for common rescaling factors. Only the finite residue cases, concrete arithmetic, and indicated polynomial identities are Lean-kernel checked. The geometry, valuation argument, use of Hasse and Hensel, and the kite proof below are paper-level. No site lease, note, submission, or public write was made.

## 1. Status, prior work, and the exact scope

- [Original MSE question, including post and author comments](https://math.stackexchange.com/questions/4806891/does-there-exist-a-midsquare-with-natural-sides-and-diagonal): no displayed solution. The definition mentions orthogonal equal diagonals; the author explicitly describes an intersection of the diagonals and positive segment lengths. The algebraic search itself can overinclude; the table only claims square discriminants.
- [Live Left to Solve TXT](https://lefttosolve.com/p/mse-4806891/agent.txt): read-only status observed as open, 0 active; it states the existential `OMA.S_mse_4806891.main` over natural `a b c d e` with two strict triangle systems, `a²+c²=b²+d²`, the larger-root bound `a²+c²≤2e²`, and the expanded quartic. Prior notes already give a signed-disk normal form and report exact search up to diagonal 2,000,000. Neither is a new claim here.
- Exact-name GitHub search returned [#36490](https://github.com/lefttosolve2/open-math-agents/pull/36490/files), merged **statement only**; [#14983](https://github.com/lefttosolve2/open-math-agents/pull/14983/files), closed/unmerged **statement only** with both open diagonal segments required to intersect; and [#297501](https://github.com/lefttosolve2/open-math-agents/pull/297501/files), open with just R1 and H2, receipts [99274](https://lefttosolve.com/r/99274) and [99275](https://lefttosolve.com/r/99275) observed queued. H2 classifies a fixed pair of normalized adjacent-side sums. H1, finding an admissible rational pair, is still unproved in the batch. Neither the exact existence, nor its nonexistence, is submitted by these PRs.

### Geometry of the distinction

Set `A=a²/e²`, `B=b²/e²`, `C=c²/e²`, `D=d²/e²`, and let

```
X=(1+A−B)/2, Y=(1+B−C)/2.
```

The rearranged quartic makes `X²+Y²=A` (a polynomial identity independently checked in `AlgebraBridge.lean`); differences give the remaining corner distances squared `(X−1)²+Y²=B`, `(X−1)²+(Y−1)²=C`, `X²+(Y−1)²=D`. Conversely those definitions imply the quartic and balance. The larger-root condition is `X²+Y²≤X+Y`, i.e. the unit-square **circumdisk**. Strict triangle inequalities across the first diagonal exclude exactly `Y=0` and `Y=1` once the corner relations hold: use vertices `P₁=(X,0)`, `P₂=(0,Y)`, `P₃=(X−1,0)`, `P₄=(0,Y−1)`. These give the distances, with equal-length diagonal segments and perpendicular supporting lines. Both open diagonal segments contain the origin exactly when `0<X<1` and `0<Y<1`, which is equivalent to the strict convex source reading. Those are the two inequalities `|a²−b²|<e²`, `|b²−c²|<e²`; without subtraction in Nat, each splits into two `u²<v²+e²` inequalities.

In the #297501 parametrization `a/e=(r+s w)/2`, `b/e=(r−s w)/2`, `c/e=(s−r w)/2`, `d/e=(s+r w)/2`, write `u=r²,v=s²,z=w²=1−1/T`. The convex additions are precisely `uvz<1` and `|u−v|<4T`, because the two normalized squared-side differences are `rsw` and `(u−v)(1−z)/4`. This is a scope suggestion, not a changed target or solution.

**Exact diagnostics for the real/geometric implication, not natural-number witnesses:** `check.py` checks all 11 source rows, and finds rows 2, 3, 7, and 9 in the disk's exterior caps. For example, `(a,b,c,d)=(41,181,289,229)`, `e²=49202`, gives `(X,Y)=(9061/49202,−779/49202)`. The other direction can be stress-tested while keeping the diagonal natural: `e=148`, `(eX,eY)=(-20,99)` has vertices `(-20,0),(0,99),(-168,0),(0,-49)` and sides `(101,195,175,√2801)`; here the horizontal diagonal does not reach the origin. Both examples satisfy the algebra with real lengths, but the first has irrational `e` and the second has an irrational side. They disprove the automatic geometric reconstruction of a **convex** quadrilateral from the algebraic conditions, not logical equivalence of the two unresolved existential statements (nor either statement itself).

## 2. Kite impossible: short independent proof of a known special case

The MSE author explicitly asks about equal adjacent-side pairs. This is the midline case, already ruled out by [Yang Ji, Theorem 2](https://arxiv.org/pdf/2105.05250). Here is an independent area-one argument. If two adjacent corner distances of a square are equal, the point lies on the corresponding midline. Orient it as `x=L/2`. Write the horizontal distance `L/2` as unit length and let `u=2y/L`, `v=2(L−y)/L`; then `u+v=2`. All four corner distances rational would make both `1+u²` and `1+v²` rational squares. This argument also allows `u,v` signed.

Put `s=√(1+u²)+u`, `t=√(1+v²)+v`, both positive rational. Then `s−1/s=2u` and `t−1/t=2v`. Set `U=1/s+1/t=s+t−4>0` and `V=U(s−t)`. The identity `(s−t)²=(s+t)²−4st`, with `Ust=s+t`, gives

```
V²=U(U+4)[U(U+4)−4].
```

Let `x=(U+2)/2`, `y=V/4`, so `x>1` and `y²=(x²−1)(x²−2)`. Here `y≠0`, since `x=1` is excluded and `x²=2` has no rational solution. Putting `R=x²−1` and `S=xy` now gives `S²=R(R−1)(R+1)`, with `R>1` and `S≠0`. The positive rational sides `(R²−1)/|S|`, `2R/|S|`, `(R²+1)/|S|` form a right triangle of area `R(R²−1)/S²=1`, impossible by Fermat's right-triangle theorem.

For completeness, a short descent for this last step: clear denominators and choose an integral right triangle with square area and least hypotenuse. Dividing out a common divisor leaves an integral right triangle whose area, an integer, is still a rational square, and hence an integer square. Write its legs as `2mn,m²−n²` by the primitive Pythagorean parametrization. The factors `m,n,m+n,m−n` of the area are pairwise coprime, so each is a square: `m=u₀²,n=v₀²,m+n=r²,m−n=s²`. Here `r,s` are odd; `2n=r²−s²` is a multiple of 8, thus `v₀` is even. The legs `(r+s)/2,(r−s)/2` form a positive integral right triangle with hypotenuse `u₀` and area `(v₀/2)²`, a strictly smaller hypotenuse. Contradiction.

Equal opposite corner distances put the point on a square diagonal line, where at least one of the distances to the two corners on that line is a nonzero rational multiple of `√2`. Thus for the original problem all four side lengths would have to be pairwise distinct. In R1, the kite slice `w=0` and the symmetry slice `r=s` are both impossible. This is a special case, not H1.

## 3. Sharp local bound on the coordinate-to-length rescaling

Let integers `L>0,x,y` satisfy `gcd(L,x,y)=1`, with `R00,R10,R01,R11` all positive integer corner distances in the square `[0,L]²`. This is applicable to the original convex problem by clearing rational coordinate denominators and dividing common coordinate factors (an integer whose square root is rational has integer square root). The argument works for arbitrary signed `x,y` as well. Write `g=gcd(L,R00,R10,R01,R11)` and `e=L/g`; these are respectively the common scale and primitive diagonal. For a prime `p|g`, let `k=v_p(g)>0`, `m=v_p(L)`. Then:

1. `p≡1 mod 4` and `m≥2k`.
2. For `p=5` or `p=13`, `m≥2k+1`, i.e. `v_p(e)>v_p(g)`. In particular `g·rad(gcd(g,65))` divides `e`.
3. When `p=17,m=2k`, all four normalized roots `Rij/p^k` are units and `−2 x (L/p^m)` is a nonsquare mod 17. With `i=y/x=4` mod 17 the normalized offset is `z=6`; with `i=13` it is `z=10`.
4. The valuation lower bound in (1)–(2) is exact **locally over `Z_p`**: for every `k≥1`, primitive p-adic coordinate configurations with these valuations exist iff `p≡1 mod 4` and `m≥2k+1` at 5,13, and iff `p≡1 mod 4` and `m≥2k` at the other primes. This does not claim a global integer witness or simultaneous real convexity.

### Necessity and finite residue geometry

For `p|g`, `x²+y²≡0 mod p`, and at least one coordinate is a unit. Thus both are units; `p=2` is impossible by mod 4 (two odd squares sum to 2 mod 4). For odd `p` we get `−1` square. Since `R10²−R00²=L(L−2x)` has valuation exactly `m` and both distances are divisible by `p^k`, necessarily `m≥2k`. At equality, put `i=y/x`, `h=−2x(L/p^m)` in `F_p`, and `z=(R00/p^k)²/h`. The four squared distances divided by `p^{2k}` reduce to `h` times `z,z+1,z+i,z+1+i`, in geometric order `(00,10,01,11)`. So their nonzero members before multiplying by `h` must all be squares, or all nonsquares. The four offsets are distinct. Kernel certificates check both roots of `i²=−1` at each of 5, 13, and 17; at 17 the two tuples contain no zero and have the all-nonsquare class. This is different from the existing mod-25 test in the Left to Solve notes: that test assumes `5∤e`; this result controls the rescaling sector `5|g` and hence `5|e`.

### Hasse count and attainability

For the four shifts `s_j=0,1,i,1+i`, write `χ` for the quadratic character, extended by `χ(0)=0`. For each `t`, let `I(t)=1` if the nonzero character values `χ(t+s_j)` all agree, otherwise 0. Direct expansion yields

```
8 I(t) ≥ 1 + Σ_{j<k}χ((t+s_j)(t+s_k)) + χ(∏_j(t+s_j)).
```

If none vanish, equality holds by the two all-one-sign product indicators. At a zero, the right side is 4 if the other three signs agree and 0 otherwise, which proves the inequality also there. For two distinct shifts the quadratic character sum is `−1`: after translation and scaling reduce to `χ(t(t+1))`, and count `(2t+1−2w)(2t+1+2w)=1` to get `p−1` affine points `w²=t(t+1)`. For the degree-four monic product with distinct roots, the double cover `W²=∏_j(t+s_j)` has genus 1 (branched at the four simple roots), with two rational points over infinity. Thus its character sum is at least `−1−2√p` by Hasse. Consequently the number of allowed `t` is at least `(p−7−2√p)/8>0` for every `p≥17`. The finite cases 5 and 13 are the only excluded valuation-equality primes among `p≡1 mod 4`.

To lift equality, choose an allowed `z`, and a nonzero `h` making all four normalized values squares mod `p`. Take `x=1` and `L=p^{2k}ℓ`, where `ℓ` is any unit with `−2ℓ≡h mod p`. At most one of the four residues is zero. If there is a zero, choose that corner as the anchor; otherwise choose any corner. For its coordinates indexed by `(ε,η)`, choose a `p`-adic square `A0` reducing to its required residue (if zero, take `p²` to keep the root nonzero). Solve

```
(y−η L)²=p^{2k} A0−(1−ε L)²,     y≡i mod p,
```

by Hensel's lemma, since the residue is `−1` and the derivative is a unit. All other squared distances differ from this by multiples of `p^{2k}` and have their prescribed nonzero square residues after division by `p^{2k}`. So they too are squares with valuation `2k`. For `m>2k`, the same proof with `(ε,η)=(0,0)`, `A0=1` and arbitrary unit `ℓ` makes every normalized residue 1. This establishes local attainability exactly. The real inequalities are not invoked for this local converse.

## 4. Reproduction and submission status

- `python3 check.py`: independently checks the 11 source entries, the exact supplemental `e=148` boundary example, 90 prime/root pairs, 16 comparisons with unnormalized direct search, 57 finite p-adic lifts, and 625 rational kite identities. These are arithmetic cross-checks, not substitutes for the universal proof.
- With Lean 4.33.1, run `lean FiniteCertificate.lean` and `lean AlgebraBridge.lean` (only `Std` needed). All ten theorem axiom reports are printed; these use only standard axioms `[propext, Classical.choice, Quot.sound]` as applicable, with neither additional axioms nor `native_decide`. The two concrete scope theorems have no axioms. This does not verify the full OMA target, the local theorem over all primes, or the whole kite argument in Lean.
- No basis for an official solution, disproof, or H1 PR. Mathematical local-stage notes could be archived separately after owner review, and the convexity scope can be raised separately if explicitly authorized. The quick literature/PR check found no duplicate of the `5,13` valuation-local classification, but this is not an exhaustive originality claim.
