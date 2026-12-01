import Progress

/-!
# The standard Paley graph on seventeen vertices

This is the concrete graph and edge colouring in section 5 of
`topic14/scout-literature/report.md`.  It is a known example, with no novelty
claim or new numerical search.  All definitions are copied explicitly here;
neither the report nor `Witness.lean` is a Lean dependency.

Vertices are `Fin 17`, with arithmetic modulo 17.  The allowed differences are
`{1,2,4,8,9,13,15,16} = {±1,±2,±4,±8}`.  An edge is red precisely for
differences `{1,4,13,16} = {±1,±4}`; its remaining differences `{±2,±8}` are
blue.  The red difference set is sum-free modulo 17 and the blue set is its
image under multiplication by 2.  `edgeColor_no_mono` certifies the resulting
absence of monochromatic triangles directly on vertex triples.

Every neighbourhood is explicitly enumerated by a `Fin 8` injection, in the
order `v + [1,2,4,8,16,15,13,9]`.  Its adjacency table is exactly the Wagner
graph `C8` with opposite chords.  Its triangle-freeness rules out a four-clique
in the seventeen-vertex graph.  This avoids enumerating all finite subsets of
`Fin 17` and avoids a closed seventeen-to-the-fourth vertex enumeration.

The exact Erdős 151 inequality is obtained solely from the established
`Erdos151Topic14.transversal_of_edge_coloring` theorem imported from `Progress`.
Multiplication by 3 exchanges adjacency and nonadjacency on distinct
vertices.  This also proves that every independent set has size at most 3,
so five independent colour classes cannot cover seventeen vertices.

Only the central runner is to compile this source.  The presence of closed
`decide +kernel` proofs below is not a successful central verification verdict.
-/

namespace Erdos151Paley17

open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Quadratic residues modulo 17, written as the eight signed powers of two. -/
def differences : Finset (Fin 17) := {1, 2, 4, 8, 9, 13, 15, 16}

def differenceAdj (x y : Fin 17) : Prop := y - x ∈ differences

instance : DecidableRel differenceAdj :=
  fun x y => inferInstanceAs (Decidable (y - x ∈ differences))

private theorem differenceAdj_symm :
    ∀ x y : Fin 17, differenceAdj x y → differenceAdj y x := by
  decide +kernel

private theorem differenceAdj_irrefl : ∀ x : Fin 17, ¬differenceAdj x x := by
  decide +kernel

/-- The actual seventeen-vertex simple graph, not merely an adjacency array. -/
def graph : SimpleGraph (Fin 17) where
  Adj := differenceAdj
  symm := ⟨differenceAdj_symm⟩
  loopless := ⟨differenceAdj_irrefl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel differenceAdj)

theorem graph_adj_iff (x y : Fin 17) : graph.Adj x y ↔ y - x ∈ differences := Iff.rfl

/-- Every vertex has degree eight in Mathlib's graph degree definition. -/
theorem degree_eight : ∀ v : Fin 17, graph.degree v = 8 := by
  decide +kernel

/-- Cyclic order of the eight neighbours of zero. -/
def neighborOrder : Fin 8 → Fin 17 := ![1, 2, 4, 8, 16, 15, 13, 9]

def linkVertex (v : Fin 17) (i : Fin 8) : Fin 17 := v + neighborOrder i

theorem linkVertex_injective : ∀ v : Fin 17, Function.Injective (linkVertex v) := by
  decide +kernel

/-- The eight indexed vertices are precisely the neighbours, with no extras. -/
theorem neighbor_iff :
    ∀ v w : Fin 17, graph.Adj v w ↔ ∃ i : Fin 8, linkVertex v i = w := by
  decide +kernel

/-- The standard Wagner graph: the eight-cycle plus four opposite chords. -/
def wagnerEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(0, 7),
   s(0, 4), s(1, 5), s(2, 6), s(3, 7)}

def wagner : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (wagnerEdges : Set (Sym2 (Fin 8)))

instance : DecidableRel wagner.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (wagnerEdges : Set (Sym2 (Fin 8)))).Adj)

/-- Every vertex link is exactly Wagner, under the complete injective indexing. -/
theorem link_adj_iff :
    ∀ (v : Fin 17) (i j : Fin 8),
      graph.Adj (linkVertex v i) (linkVertex v j) ↔ wagner.Adj i j := by
  decide +kernel

private theorem wagner_no_triangle :
    ∀ i j k : Fin 8, ¬(wagner.Adj i j ∧ wagner.Adj i k ∧ wagner.Adj j k) := by
  decide +kernel

theorem wagner_cliqueFree_three : wagner.CliqueFree 3 := by
  intro t ht
  obtain ⟨i, j, k, hij, hik, hjk, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact wagner_no_triangle i j k ⟨hij, hik, hjk⟩

/-- A putative four-clique gives a triangle in one of the certified links. -/
theorem no_four (x y z w : Fin 17) :
    ¬(graph.Adj x y ∧ graph.Adj x z ∧ graph.Adj x w ∧
      graph.Adj y z ∧ graph.Adj y w ∧ graph.Adj z w) := by
  rintro ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
  obtain ⟨i, rfl⟩ := (neighbor_iff x y).mp hxy
  obtain ⟨j, rfl⟩ := (neighbor_iff x z).mp hxz
  obtain ⟨k, rfl⟩ := (neighbor_iff x w).mp hxw
  exact wagner_no_triangle i j k
    ⟨(link_adj_iff x i j).mp hyz, (link_adj_iff x i k).mp hyw,
      (link_adj_iff x j k).mp hzw⟩

/-- Standard K4-freeness, obtained without finite-subset enumeration. -/
theorem graph_cliqueFree_four : graph.CliqueFree 4 := by
  intro t ht
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ :=
    Finset.card_eq_four.mp ht.card_eq
  exact no_four x y z w
    ⟨ht.isClique (by simp) (by simp) hxy,
      ht.isClique (by simp) (by simp) hxz,
      ht.isClique (by simp) (by simp) hxw,
      ht.isClique (by simp) (by simp) hyz,
      ht.isClique (by simp) (by simp) hyw,
      ht.isClique (by simp) (by simp) hzw⟩

/-- Red differences: plus or minus 1 and plus or minus 4. -/
def redDifferences : Finset (Fin 17) := {1, 4, 13, 16}

/-- Blue differences: plus or minus 2 and plus or minus 8. -/
def blueDifferences : Finset (Fin 17) := {2, 8, 9, 15}

/-- True denotes red.  Nonedges have color false, whose values are immaterial. -/
def edgeColor (x y : Fin 17) : Bool := decide (y - x ∈ redDifferences)

theorem edgeColor_symmetric : ∀ x y : Fin 17, edgeColor x y = edgeColor y x := by
  decide +kernel

theorem edgeColor_red_iff :
    ∀ x y : Fin 17, edgeColor x y = true ↔ y - x ∈ redDifferences := by
  decide +kernel

theorem edgeColor_blue_iff :
    ∀ x y : Fin 17, graph.Adj x y →
      (edgeColor x y = false ↔ y - x ∈ blueDifferences) := by
  decide +kernel

/-- The prescribed red/blue edge colouring has no monochromatic triangle.
The closed check ranges over triples of seventeen vertices and one Bool. -/
theorem edgeColor_no_mono :
    ∀ x y z : Fin 17, graph.Adj x y → graph.Adj x z → graph.Adj y z →
      ∀ b : Bool, ¬(edgeColor x y = b ∧ edgeColor x z = b ∧ edgeColor y z = b) := by
  decide +kernel

/-- The exact original inequality, specialized to this explicit graph.
No theorem asserting the universal open conjecture is used. -/
theorem exact_root_inequality :
    graph.cliqueTransversalNumber ≤ 17 - Erdos151.H 17 :=
  Erdos151Topic14.transversal_of_edge_coloring graph edgeColor
    edgeColor_symmetric edgeColor_no_mono

/-- The whole vertex set already violates the seven-degree deletion condition. -/
theorem not_seven_degree_elimination :
    ¬(∀ S : Finset (Fin 17), S.Nonempty →
      ∃ v ∈ S, (S.filter (graph.Adj v)).card ≤ 7) := by
  intro h
  obtain ⟨v, _, hv⟩ := h Finset.univ ⟨0, Finset.mem_univ 0⟩
  have hcount : ∀ x : Fin 17, (Finset.univ.filter (graph.Adj x)).card = 8 := by
    decide +kernel
  rw [hcount v] at hv
  omega

/-- Multiplication by the nonresidue 3 exchanges edges and nonedges. -/
theorem multiply_three_adj_iff :
    ∀ x y : Fin 17, graph.Adj (3 * x) (3 * y) ↔ x ≠ y ∧ ¬graph.Adj x y := by
  decide +kernel

/-- Every independent set has at most three vertices, using the explicit
self-complementation map and the proved K4 exclusion. -/
theorem independent_card_le_three (s : Finset (Fin 17))
    (hs : graph.IsIndepSet (s : Set (Fin 17))) : s.card ≤ 3 := by
  by_contra! hlarge
  obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card from by omega)
  have hadj : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → graph.Adj (3 * u) (3 * v) := by
    intro u hu v hv hne
    exact (multiply_three_adj_iff u v).mpr ⟨hne, hs (hts hu) (hts hv) hne⟩
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ :=
    Finset.card_eq_four.mp ht4
  exact no_four (3 * x) (3 * y) (3 * z) (3 * w)
    ⟨hadj x (by simp) y (by simp) hxy,
      hadj x (by simp) z (by simp) hxz,
      hadj x (by simp) w (by simp) hxw,
      hadj y (by simp) z (by simp) hyz,
      hadj y (by simp) w (by simp) hyw,
      hadj z (by simp) w (by simp) hzw⟩

/-- Five color classes contain at most fifteen vertices, so the graph lies
outside the five-colorability sufficient condition. -/
theorem not_five_colorable : ¬graph.Colorable 5 := by
  rintro ⟨f⟩
  let fiber (b : Fin 5) : Finset (Fin 17) := Finset.univ.filter (fun v => f v = b)
  have hsmall : ∀ b : Fin 5, (fiber b).card ≤ 3 := by
    intro b
    apply independent_card_le_three
    intro x hx y hy _ hxy
    have hx' : f x = b := (Finset.mem_filter.mp hx).2
    have hy' : f y = b := (Finset.mem_filter.mp hy).2
    exact f.valid hxy (hx'.trans hy'.symm)
  have hcount : (∑ b : Fin 5, (fiber b).card) = 17 := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 17)))
        (t := (Finset.univ : Finset (Fin 5))) (f := fun v => f v)
        (by intro v _; exact Finset.mem_univ (f v))).symm
  have hcap : (∑ b : Fin 5, (fiber b).card) ≤ 15 := by
    calc
      _ ≤ ∑ _b : Fin 5, (3 : ℕ) := Finset.sum_le_sum (fun b _ => hsmall b)
      _ = 15 := by norm_num
  omega

theorem chromaticNumber_gt_five : (5 : ℕ∞) < graph.chromaticNumber := by
  apply lt_of_not_ge
  intro h
  exact not_five_colorable ((SimpleGraph.chromaticNumber_le_iff_colorable (n := 5)).mp h)

/-- Concrete example beyond both seven-degree elimination and five colors,
with the exact desired transversal bound nonetheless proved. -/
theorem paley17_certificate :
    Fintype.card (Fin 17) = 17 ∧ graph.CliqueFree 4 ∧
      (∀ v : Fin 17, graph.degree v = 8) ∧
      (∀ x y : Fin 17, edgeColor x y = edgeColor y x) ∧
      (∀ x y z : Fin 17, graph.Adj x y → graph.Adj x z → graph.Adj y z →
        ∀ b : Bool, ¬(edgeColor x y = b ∧ edgeColor x z = b ∧ edgeColor y z = b)) ∧
      (¬graph.Colorable 5) ∧
      graph.cliqueTransversalNumber ≤ 17 - Erdos151.H 17 :=
  ⟨rfl, graph_cliqueFree_four, degree_eight, edgeColor_symmetric,
    edgeColor_no_mono, not_five_colorable, exact_root_inequality⟩

end Erdos151Paley17
