# Hofstadter's continuous Q: the seed proof and the first second-derivative jumps

## Sources, status and scope

This concerns original queue #38, [Stefan Kohl's MO 134290](https://mathoverflow.net/questions/134290/the-functional-equation-of-hofstadters-q-sequence). The [Left to Solve agent brief](https://lefttosolve.com/p/mo-134290/agent.txt) supplies a short polynomial theorem, copied literally into TARGET.txt. The [proof index](https://wiki.lefttosolve.com/api/problem/mo-134290) listed one open statement and no indexed proof file on December 21, 2026 UTC. The brief reports an old Genbox submission event (November 30) and statement-formalization PR #88254 (December 6); a submission event is not an accepted proof, and we did not fetch that PR or infer its contents. The [human page](https://lefttosolve.com/p/mo-134290) explicitly marks the statement **held for review** because it checks a worked seed rather than the open source questions. We did not take a lease, contact anyone, access GitHub, or attempt official validation/registration. It would be wrong to submit this merely because it is indexed open without checking that hold.

CubicSeed.lean proves the exact *displayed* stock type, under the standalone name `ContinuousQSeed.stock_literal`. It does not import the unavailable production `OMAStatements.S_mo_134290` in this environment and does not claim an official submission, checker result, solution score, or answer to the full source questions. Kohl gives the cubic and the first-order gluing idea; earlier internal ALGEBRAIC.md derives the seed conditions and real piecewise-polynomial properties on paper. The earlier held meromorphic stage covers a different global pole question. The additional scope here is a kernel proof of cubic rigidity, the exact mismatch at the first junction and actual failure of twice differentiability there, plus a distinct paper verification of the sign reversal at the next integer junction. No historical priority is asserted.

## 1. Exact stock result and unique positive, first-order-matching cubic

Put
\[
 p_a(x)=1+(x-1)(x-2)\bigl(\tfrac12+a(x-3)\bigr),\qquad
 a_\pm=(9\pm\sqrt{89})/4.
\]
Its monomial expansion is exactly the displayed stock polynomial. In particular \(p_a(1)=p_a(2)=1\) and \(p_a(3)=2\). The value condition for continuing the equation at 3 is therefore automatic. The first derivative values at \(1,2,3\) are \(2a-\tfrac12,\ \tfrac12-a,\ \tfrac32+2a\). The right branch \(r_a(x)=p_a(x-p_a(x-1))+p_a(x-p_a(x-2))\) consequently gives
\[
 r_a'(3)-p_a'(3)=\tfrac12(2a^2-9a-1).
\]
The quadratic has exactly the roots \(a_\pm\). For \(a_-\in(-1/4,0)\) and \(x\le3\), the last factor in \(p_a(x)\) is nonnegative. Off the open interval (1,2), the product of the first two factors is nonnegative, so \(p_a(x)\ge1\). On (1,2), the first factor product is at least \(-1/4\) and the last factor is at most 1. Thus \(p_{a_-}(x)\ge3/4>0\) on the whole seed ray. This gives each conjunct of the literal stock statement, including ordinary deriv, in Lean.

Conversely let \(p(x)=ax^3+bx^2+cx+d\), allowing degree at most 3, with \(p(1)=p(2)=1\) and value matching at 3. Then \(p(3)=2\) and the order-at-most-two polynomial \(p-p_a\) vanishes at 1,2,3. Hence \(p=p_a\); Lean instead solves these exact coefficient equations linearly. If the seed also has first-jet match, \(a\) is one of the displayed roots. The positive root gives \(p(0)=2-6a_+<0\), so \(p_{a_-}\) is the unique such seed positive on \(x\le3\). The full implication for arbitrary real coefficients is checked by positive_matched_cubic_unique.

## 2. The first junction (entire theorem kernel-checked)

Let \(a=a_-\) and suppose any real function \(f\) equals \(p_a\) for \(x\le3\) and obeys the source recurrence for \(3<x<7/2\). On this interval \(x-1,x-2<3\); since \(p_a\ge3/4\) on the seed ray, both inner arguments \(x-f(x-j)\) are below 3 as well. Thus \(f(x)=r_a(x)\) there, without assuming any later continuation, differentiability, or discreteness.

For \(p=p_a\), the second derivative of the \(j\)-th term is
\[
 p''(x-p(x-j))(1-p'(x-j))^2-p'(x-p(x-j))p''(x-j)\quad(j=1,2).
\]
Hence the raw right-minus-left second derivative at 3 is \(-\tfrac12(2a^2+12a-1)\), which simplifies at either first-matching root to \(-21a/2\). In particular no cubic with the normalized first-jet conditions can match the second derivative too, even if positivity is dropped.

At \(a=a_-\), the actual one-sided derivatives of \(f'\) exist and differ by
\[
 J_3 =-\tfrac{21}2 a_-=\frac{21(\sqrt{89}-9)}8>0.
\]
The first derivatives agree at 3 by the two one-sided slope limits, and \(f'\) is continuous at 3. If \(f'\) were differentiable there, its one-sided derivatives would be equal, contradicting the formula. Lean proves the source-interval identification, the actual derivative gluing, the two one-sided derivatives of deriv f, continuity of deriv f there, and the failure of differentiability of deriv f at 3, in source_first_branch, source_junction and source_deriv_continuous. No reliance on an arbitrary extension far to the right, or on numerical finite differences.

## 3. The next junction (paper branch identification, exact ring replay)

Assume furthermore the recurrence holds on a neighborhood of 4; the original global extension thus satisfies this hypothesis. Let \(p=p_{a_-},r=r_{a_-}\). Near 4, the first inner argument \(x-f(x-1)\) stays below 3 by continuity at 3, and equals 2 at \(x=4\). The other inner argument \(x-p(x-2)\) equals 3 at 4 and has derivative \(1-p'(2)=\tfrac12+a_->0\). Its difference from 3 changes sign exactly at 4 within a sufficiently small open neighborhood, by continuity of the polynomial derivative and the mean value theorem. Also \(x-2<3\) and \(x-1\) lies within the first gluing neighborhood. Therefore the left and right branch polynomials at 4 are respectively
\[
 r(x),\qquad p(x-r(x-1))+r(x-p(x-2)).
\]
Their first jets match, because the inner and outer substitutions use the same first jets of \(p\) and \(r\) at 3. In the first term the incoming second-derivative jump contributes \(-p'(2)J_3\), and in the second the outgoing jump contributes \((1-p'(2))^2J_3\). Therefore
\[
 J_4=J_3\,[(1-p'(2))^2-p'(2)]
     =J_3\,\frac{119-13\sqrt{89}}8<0.
\]
So the same extension fails to be twice differentiable at the next integer junction, 4, as well, with reversed jump sign. In this paragraph the branch/one-sided gluing is paper; Lean verifies the resulting coefficient expression and its strict sign. Exact independent symbolic expansion differentiates both branch polynomials and checks the formula, with no sampled approximation.

## 4. Replay and limits

Use Lean 4.33.1 + the pinned Mathlib dependencies, with flags --threads=1 --trust=0 --stdin, feeding CubicSeed.lean on standard input. All 21 dependency audits report standard axioms only. Run verify.py with Python 3 without dependencies. It constructs actual polynomial composition in \(\mathbb{Q}[z]/(2z^2-9z-1)\) using rational polynomial arithmetic, differentiates the independently expanded branches, checks exact two-jet data at 3 and 4, and checks signs via rational isolation of the square root. This does not assert that every other junction fails second differentiability or solve the integer totality or whole-line/global existence parts of the MO question. No official validation or GitHub work took place.
