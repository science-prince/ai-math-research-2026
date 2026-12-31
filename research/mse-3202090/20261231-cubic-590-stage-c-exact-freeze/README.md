# Cubic 590 analytical Stage C — exact untriggered plan

This is the connected transitive import closure for the proposed Lean theorem. Not a proof outcome, finite range extension, official stock run, or official submission. Current closed Lean bound is `q<268336125` (#757), and actual finite coverage remains 576 grid slots; `q<205379000` is presently a paper bound.

The exact candidate is:

```lean
theorem q_upper_even_590 (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q<p)
    (hm : 14≤m) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    q<205379000
```

Public project `gh/science-prince/ai-math-research-2026`; branch `ci/deeper-mathlib-20261230`; exact expected parent `1f8696149f72ed48906bca39e4535cd346ee57f2`. Only one nonforce fast-forward after a live Free balance and exact four file hashes are confirmed. No retries, payments, private repositories, permanent caches, official workflow, or finite batches. Expected full one-worker outcome: 330–380s, 110–127 credits. Hard outer command 443s +2s kill grace, 480s from trigger /160-credit total maximum; cancel if still active at 460s. CircleCI large is 20 credits/minute. First source, environment, Lean, or audit error stops; preserve actual logs. Last completed B1 was 2m34s /52 credits, and the 645 benchmark #757 was 5m13s /105 credits. Last observed Free balance after B1: 24,047 (5,953 used); verify again before launch.

| Stage dependency gate | Modules added | Named audit commands | Terminal gate |
|---|---:|---:|---|
| PureNormalizationDependencies | 10 | 85 | pure prelude |
| Normalization | 6 | 47 | Cubic590NormalizedBudget |
| ActualJoint | 6 | 502 | Cubic590RealJoint |
| SameMinorWeighted | 12 | 70 | Cubic590WeightedUpper |
| Terminal | 5 | 19 | Cubic590Terminal |
| FullAnalytic | 10 | 45 | Cubic590FullAnalytic |

Six direct external Mathlib imports come only from the closure. Sources and exact named audits are pinned in the 49-entry manifest. 16 previously accepted B1, 12 previously accepted shared 645, 9 accepted body-only local (separate module packaging unrun), 3 new pure integrations and 9 new concrete modules. The 10 Init prerequisites go before the cache; the 399,231-byte old root aggregate is deliberately outside NormalizedBudget's closure and only rebuilt if it passes. The same old aggregate took 62.361s /479 standard audits in #757. Both actual `.olean` per requested module and actual axiom logs are required, culminating in the exact named audit of `Cubic590FullAnalytic.q_upper_even_590`. Existing modules are rebuilt solely because their import artifacts are needed fresh in the same worker; don't count as new.

Offline validation checked hashes of 16 real B1 archived logs against the provider snapshot, matched its 108 audits, parsed five representative exact sources, rejected a wrong final name and a sorry leak, and checked synthetic success and two first-error boundaries. The synthetic checks audit control flow only, never assert Lean acceptance; remote checker still unrun at this archive.
