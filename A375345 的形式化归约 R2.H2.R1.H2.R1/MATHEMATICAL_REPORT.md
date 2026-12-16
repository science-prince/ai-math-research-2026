# Mathematical Report: `oeis-a375345.R2.H2.R1.H2.R1`

## 1. Target Problem & Node Status
- **Problem**: `#18` `oeis-a375345` (`lefttosolve2/open-math-agents`)
- **Parent Node**: `OMA.R_oeis_a375345_R2_H2_R1.H2` (0 competing PRs as of 2026-12-15)
- **Target Signature**:
  ```lean
  ∀ p q : ℕ, (p * q).minFac = p → p.Prime → Odd p → 1 < q → Odd q →
    ¬ (p * q + p - 1).Prime → (p * q + p - 1).minFac < 2 * p + 1 →
    let r := (p * q - p) / 2 - 1
    let x := (p * q + p) / 2 + p
    ((List.range r).foldl (fun z i => z + Nat.gcd z (r - i)) x).Prime
  ```

## 2. Structural Number-Theoretic Analysis
Let $t = pq + p - 1$ and $m = t.\mathrm{minFac}$.
1. **Parity & Lower Bound**: Since $p, q$ are both odd and $p$ is an odd prime ($p \ge 3$), $pq + p$ is even, so $t = pq + p - 1$ is strictly odd. Since $t$ is composite and odd (with $q \ge p \ge 3$, so $t \ge 11$), its least prime factor $m = t.\mathrm{minFac}$ is an odd prime, hence $m \ge 3$.
2. **Exact Partition (`R2.H2.R1.H2.R1`)**:
   - **`H1`**: $m = 3$ (which automatically forces $p \ge 5$ since $3q + 2 \equiv 2 \pmod 3$, and $3 \mid pq + p - 1$).
   - **`H2`**: $5 \le m < 2p + 1$ (covering all $p = 3$ instances where $m = 5$, as well as general $m \ge 5$ instances).

## 3. Verification
- **Lean 4.33.1 Strict Kernel**: `STRICT_COMPILE_EXIT=0` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only
- **Official `lint.py --code`**: `{"ok": true, "errors": []}`
