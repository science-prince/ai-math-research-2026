import WholePrefixJoin
import RemainingH1

namespace CubicPhase2480

/-- Excludes this entire exponent class without any a priori bound on the
    primes. The analytic 590³ cutoff supplies the finite interval. -/
theorem no_even_cubic_phase2480 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (phase : m%2520=2480) :
    p^3≠q^m+(p-q) := by
  intro eqn
  have m0 : m%2520≤m := Nat.mod_le _ _
  have hm : 14≤m := by omega
  have ev : m%2=0 := by
    rw [←Nat.mod_mod_of_dvd m (show 2∣2520 by decide),phase]
  obtain ⟨j,hj⟩ := DeeperExactCubicH1.even_base_grid hq op oq qp ev eqn
  have upper := Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn
  have bound : j<8557458 := by omega
  have pn : CubicInitPhaseBlock.NoFactors (25+24*j) :=
    CubicRemainingH1.prime_noFactors _ (hj ▸ hq)
  apply phase_entire_grid p m j bound phase pn
  rw [←hj]
  omega

#print axioms no_even_cubic_phase2480
end CubicPhase2480

