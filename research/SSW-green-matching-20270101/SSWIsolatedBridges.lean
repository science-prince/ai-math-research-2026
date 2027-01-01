import Init

namespace SSWIsolated
universe u
variable {V : Type u}

/-- Two alternating ordered palettes cannot occur consecutively on four core vertices. -/
theorem forbidden_green_return {G : V → V → Prop}
    (trans : ∀ {u v w}, G u v → G v w → G u w)
    {p q r s : V} (pq : G p q) (qr : G q r) (sp : G s p)
    (no_sr : ¬ G s r) : False :=
  no_sr (trans (trans sp pq) qr)

/-- Failure of a return through either anchor forces both colors to switch places. -/
theorem adjacent_palette_swap (a b a' b' : Bool)
    (no_u : ¬ (!b' = a)) (no_v : ¬ (!a' = b)) : a' = b ∧ b' = a := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

/-- Opposite mixed colors exclude both colors on an inter-core reach. -/
theorem opposites_exclude (c a : Bool) (if_a : c = a → False)
    (if_not_a : c = !a → False) : False := by
  cases c <;> cases a <;> simp_all

/-- If a directed three-member SCC existed without the edge between p and q,
    both of those vertices would have to point to w, leaving w no exit. -/
theorem triple_forces_shared_edge {E : V → V → Prop}
    (asym : ∀ {v w}, E v w → ¬ E w v)
    {p q w : V} (hp : E p q ∨ E p w) (hq : E q p ∨ E q w)
    (hw : E w p ∨ E w q) : E p q ∨ E q p := by
  rcases hp with h | h
  · exact Or.inl h
  rcases hq with j | j
  · exact Or.inr j
  rcases hw with k | k
  · exact False.elim (asym h k)
  · exact False.elim (asym j k)

/-- Two triples of differently colored edges cannot both force the shared pair. -/
theorem shared_edge_two_color_contradiction {A B : V → V → Prop}
    (exclusive : ∀ {v w}, A v w → ¬ B v w)
    (no_reverse : ∀ {v w}, A v w → ¬ B w v)
    {p q : V} (ha : A p q ∨ A q p) (hb : B p q ∨ B q p) : False := by
  rcases ha with a | a <;> rcases hb with b | b
  · exact exclusive a b
  · exact no_reverse a b
  · exact no_reverse a b
  · exact exclusive a b

inductive GreenWalk (G : V → V → Prop) : V → V → Prop where
  | zero (x : V) : GreenWalk G x x
  | step {x y z : V} : G x y → GreenWalk G y z → GreenWalk G x z

/-- A monochromatic directed path that starts on one side and ends on the other
    has an actual edge in the direction of crossing. -/
theorem actual_green_crossing {G : V → V → Prop} {Out : V → Prop}
    {x y : V} (walk : GreenWalk G x y) (start : Out x) (finish : ¬ Out y) :
    ∃ v w, Out v ∧ ¬ Out w ∧ G v w := by
  induction walk with
  | zero _ => exact False.elim (finish start)
  | @step a b _ edge _ ih =>
    by_cases mid : Out b
    · exact ih mid finish
    · exact ⟨a, b, start, mid, edge⟩

/-- The final arc-count bound once all undirected color components have ≥3 vertices. -/
theorem color_arc_count {n edges components : Nat}
    (sizes : 3 * components ≤ n) (connected : n ≤ edges + components) :
    (2 * n + 2) / 3 ≤ edges := by omega

end SSWIsolated
#print axioms SSWIsolated.forbidden_green_return
#print axioms SSWIsolated.adjacent_palette_swap
#print axioms SSWIsolated.opposites_exclude
#print axioms SSWIsolated.triple_forces_shared_edge
#print axioms SSWIsolated.shared_edge_two_color_contradiction
#print axioms SSWIsolated.actual_green_crossing
#print axioms SSWIsolated.color_arc_count
