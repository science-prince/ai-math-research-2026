import V788Physical

namespace A023393LiteralCover
open A023393LiteralChartOrders

def Tree.leaves : Tree→List Nat
  | .cell n => [n]
  | .emptyAcute => []
  | .cut _ _ p q => p.leaves++q.leaves
  | .tighten _ _ p => p.leaves

theorem cover_sound_with_id {bases : Nat→RadiusBox} {b : RadiusBox} {tree : Tree} {r : Fin 7→ℝ}
    (checked : runs bases b tree = true) (inside : InBox b r)
    (ord : Monotone r) (cap : r 4+r 5≤6376)
    (r0 : 0≤r 0) (r1 : 0≤r 1) (acute : 4000000≤r 0^2+r 1^2) :
    ∃ n∈tree.leaves, n<55 ∧ InBox (bases n) r := by
  induction tree generalizing b with
  | cell n =>
    have C := Bool.and_eq_true_iff.mp checked
    exact ⟨n,by simp [Tree.leaves],of_decide_eq_true C.1,in_same_box C.2 inside⟩
  | emptyAcute =>
    have g : b.hi 0^2+b.hi 1^2<4000000 := of_decide_eq_true checked
    have h : (b.hi 0:ℝ)^2+(b.hi 1:ℝ)^2<4000000 := by exact_mod_cast g
    have g0 := (inside 0).2
    have g1 := (inside 1).2
    have H0 := (sq_le_sq₀ r0 (r0.trans g0)).2 g0
    have H1 := (sq_le_sq₀ r1 (r1.trans g1)).2 g1
    exfalso
    linarith only [H0,H1,h,acute]
  | cut i k a c ih1 ih2 =>
    have C := Bool.and_eq_true_iff.mp checked
    rcases split_complete b i k inside with Q | Q
    · obtain ⟨n,hn,E⟩ := ih1 C.1 Q
      exact ⟨n,by simp [Tree.leaves,hn],E⟩
    · obtain ⟨n,hn,E⟩ := ih2 C.2 Q
      exact ⟨n,by simp [Tree.leaves,hn],E⟩
  | tighten e w z ih =>
    exact ih (Bool.and_eq_true_iff.mp checked).2
      (sound_tightening (Bool.and_eq_true_iff.mp checked).1 inside ord cap)

def rootClass (e : Entry) : Nat := (if e.mode=12 then 0 else if e.mode=14 then 2 else 4) +
  if e.style=0 then 0 else 1
def rootChart (e : Entry) : ChartPair :=
  pairs[(rootClass e)]?.getD ⟨[],[]⟩

def respectsRootChart (e : Entry) : Bool :=
  e.tree.leaves.all (fun n=>decide ((classes[n]?).getD 0=rootClass e))

theorem every_true_chart : entries.all respectsRootChart=true := by decide +kernel

theorem provenance {e : Entry} (h : e∈entries) {n : Nat} (hn : n∈e.tree.leaves) :
    chartAt n=rootChart e := by
  have H := List.all_eq_true.mp every_true_chart e h
  have R : (classes[n]?).getD 0=rootClass e := of_decide_eq_true (List.all_eq_true.mp H n hn)
  simp only [chartAt,rootChart,R]

theorem exact_piece_with_chart {e : Entry} (h : e∈entries) {r : Fin 7→ℝ}
    (inside : InBox e.box r) (ord : Monotone r) (cap : r 4+r 5≤6376)
    (r0 : 0≤r 0) (r1 : 0≤r 1) (acute : 4000000≤r 0^2+r 1^2) :
    ∃ n<55, InBox (bases n) r ∧ chartAt n=rootChart e := by
  obtain ⟨n,hn,hc,hB⟩ := cover_sound_with_id (every_entry_checked e h) inside ord cap r0 r1 acute
  exact ⟨n,hc,hB,provenance h hn⟩

end A023393LiteralCover
#print axioms A023393LiteralCover.cover_sound_with_id
#print axioms A023393LiteralCover.every_true_chart
#print axioms A023393LiteralCover.exact_piece_with_chart
