import ExactCubicH1
namespace CubicEquationClassBridge

def legal120 : List Nat := (List.range 120).filter (fun e=>decide (e%6=2∨e%6=4))

theorem completeClasses_implies_cubicEquation (closed : List Nat)
    (hc : legal120.all closed.contains=true)
    (cert : ∀ p q m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q<p → 14≤m → m%120∈closed →
      p^3≠q^m+(p-q))
    (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (qp : q<p) (big : 14≤m) (cop : Nat.Coprime 3 m) : p^3≠q^m+(p-q) := by
  by_cases ev : m%2=0
  · have nd : ¬ 3∣m := ((show Nat.Prime 3 by decide).coprime_iff_not_dvd).mp cop
    have r : m%6=2∨m%6=4 := by omega
    have small : m%120∈legal120 := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      rw [Nat.mod_mod_of_dvd m (show 6∣120 by decide)]
      exact decide_eq_true r
    exact cert p q m hp hq op oq qp big (List.contains_iff_mem.mp (List.all_eq_true.mp hc _ small))
  · exact DeeperExactCubicH1.exp_odd_excluded hp hq oq qp big ev

#print axioms completeClasses_implies_cubicEquation
end CubicEquationClassBridge
