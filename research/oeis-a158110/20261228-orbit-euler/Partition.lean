import Lean

/- A core-only lemma for partitioning a finite list by an equivalence relation.
   Multiplicities are allowed, so no classical finite-set machinery is required. -/
namespace WiderA158110

private theorem filterPartition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem dvd_of_class_lengths {α : Type} (r : α → α → Bool)
    (refl : ∀ x, r x x = true)
    (symm : ∀ {x y}, r x y = true → r y x = true)
    (trans : ∀ {x y z}, r x y = true → r y z = true → r x z = true)
    (k : Nat) (xs : List α)
    (hd : ∀ x ∈ xs, k ∣ (xs.filter (r x)).length) :
    k ∣ xs.length := by
  match xs with
  | [] => exact Nat.dvd_zero k
  | x :: tl =>
    let ys := (x :: tl).filter fun y => !(r x y)
    have hshort : ys.length < (x :: tl).length := by
      have h := List.length_filter_le (fun y => !(r x y)) tl
      simpa [ys, refl] using Nat.lt_succ_of_le h
    have hrem (y : α) (hy : y ∈ ys) : k ∣ (ys.filter (r y)).length := by
      have hxy : r x y = false := by
        have hn := (List.mem_filter.mp hy).2
        cases hr : r x y <;> simp_all
      have hfilter : ys.filter (r y) = (x :: tl).filter (r y) := by
        dsimp only [ys]
        rw [List.filter_filter]
        apply List.filter_congr
        intro z _
        cases hz : r y z with
        | false => simp
        | true =>
          have hxz : r x z = false := by
            cases h : r x z with
            | false => rfl
            | true => exact Bool.noConfusion (hxy.symm.trans (trans h (symm hz)))
          simp [hxz]
      rw [hfilter]
      exact hd y (List.mem_filter.mp hy).1
    have ha := hd x (List.mem_cons_self)
    have hb := dvd_of_class_lengths r refl symm trans k ys hrem
    rw [← filterPartition (r x) (x :: tl)]
    exact Nat.dvd_add ha hb
termination_by xs.length

end WiderA158110

#print axioms WiderA158110.dvd_of_class_lengths
