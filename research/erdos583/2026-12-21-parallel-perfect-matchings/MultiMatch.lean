import Std

namespace MultiMatch

def track {V W : Type} (route : V → W → W) (x : W) (row : List V) :
    List (V × W) := row.map fun v => (v, route v x)

theorem track_nodup {V W : Type} (route : V → W → W) (x : W)
    {row : List V} (hr : row.Nodup) : (track route x row).Nodup := by
  induction row with
  | nil => exact List.nodup_nil
  | cons v tail ih =>
    simp only [track, List.map_cons, List.nodup_cons] at *
    exact ⟨fun hf => by
      obtain ⟨w, hw, heqw⟩ := List.mem_map.1 hf
      have he : w = v := congrArg Prod.fst heqw
      exact hr.1 (he ▸ hw), ih hr.2⟩

theorem track_disjoint {V W : Type} {route : V → W → W}
    (inj : ∀ v x y, route v x = route v y → x = y)
    {x y : W} (hxy : x ≠ y) {r s : List V} :
    ∀ p ∈ track route x r, ∀ q ∈ track route y s, p ≠ q := by
  intro p hp q hq hpq
  obtain ⟨u, _, hu⟩ := List.mem_map.1 hp
  obtain ⟨v, _, hv⟩ := List.mem_map.1 hq
  have h : (u, route u x) = (v, route v y) := hu.trans (hpq.trans hv.symm)
  have k : u = v := congrArg Prod.fst h
  subst v
  exact hxy (inj u x y (congrArg Prod.snd h))

theorem track_avoids_root_fibre {V W : Type} {route : V → W → W} {x : W}
    {u : V} {row : List V} (hroot : u ∉ row) :
    ∀ p ∈ track route x row, ∀ y : W, p ≠ (u, y) := by
  intro p hp y h
  obtain ⟨v, hv, heq⟩ := List.mem_map.1 hp
  have he : v = u := congrArg Prod.fst (heq.trans h)
  exact hroot (he ▸ hv)

theorem graft_simple {V W : Type} {route : V → W → W}
    (inj : ∀ v x y, route v x = route v y → x = y)
    {u : V} {x y : W} (hxy : x ≠ y) {row : List V} {body : List W}
    (hr : row.Nodup) (hroot : u ∉ row) (hb : body.Nodup) :
    (((track route x row).reverse ++ body.map (fun a => (u, a))) ++
      track route y row).Nodup := by
  have bm : (body.map fun a => (u,a)).Nodup := by
    induction body with
    | nil => exact List.nodup_nil
    | cons b tail ih =>
      simp only [List.map_cons, List.nodup_cons] at *
      refine ⟨?_, ih hb.2⟩
      intro h
      obtain ⟨a, ha, heq⟩ := List.mem_map.1 h
      have hba : a = b := congrArg Prod.snd heq
      exact hb.1 (hba ▸ ha)
  have left : (track route x row).reverse.Nodup := by
    apply List.pairwise_reverse.2
    exact (track_nodup route x hr).imp (fun h => h.symm)
  have sep : ∀ p ∈ (track route x row).reverse,
      ∀ q ∈ body.map (fun a => (u, a)), p ≠ q := by
    intro p hp q hq
    obtain ⟨a, _, h⟩ := List.mem_map.1 hq
    subst q
    exact track_avoids_root_fibre hroot p (List.mem_reverse.1 hp) a
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨left, bm, sep⟩,
    track_nodup route y hr, ?_⟩
  intro p hp q hq
  rcases List.mem_append.1 hp with hl | hm
  · exact track_disjoint inj hxy p (List.mem_reverse.1 hl) q hq
  · obtain ⟨a, _, h⟩ := List.mem_map.1 hm
    subst p
    exact (track_avoids_root_fibre hroot q hq a).symm

theorem opposite_roots_disjoint {m a b : Nat} (ha : a < m) (_hb : b < m) :
    a ≠ b + m := by omega

theorem opposite_roots_cover {m t : Nat} (ht : t < 2*m) :
    t < m ∨ ∃ j < m, t = j+m := by
  by_cases h : t < m
  · exact Or.inl h
  · exact Or.inr ⟨t-m, by omega, by omega⟩

theorem nonempty_prefix_root {V : Type} (u : V) (row : List V) (keep : Nat) :
    ((u :: row).take (keep+1)).head? = some u := by simp

theorem sparse_cycle_root_budget {q k : Nat} (h : k < q) : k+1 ≤ q := by omega

theorem crossing_degree_equation {q : Nat} (hq : 2 ≤ q) :
    2*(q-1)-1 = 2*q-3 := by omega

theorem even_degree_after_matching {q t : Nat} (hq : 2 ≤ q) (ht : 2 ≤ t) :
    (2*t-1) + (2*(q-1)-1) = 2*(t+q-2) := by omega

#print axioms track_nodup
#print axioms track_disjoint
#print axioms track_avoids_root_fibre
#print axioms graft_simple
#print axioms opposite_roots_disjoint
#print axioms opposite_roots_cover
#print axioms nonempty_prefix_root
#print axioms sparse_cycle_root_budget
#print axioms crossing_degree_equation
#print axioms even_degree_after_matching

end MultiMatch
