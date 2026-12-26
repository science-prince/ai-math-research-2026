import V808LowRailGates
namespace A023393LowProjection
open Set A023393CoarseCycles A023393RealCirculation A023393LiteralRealGateBridge
noncomputable section

inductive Family where
  | two
  | mid
  | aMed (i : Nat)
  | bMed (i : Nat)
  | aNear (i : Nat)
  | bNear (i : Nat)
  | aToHigh (i : Nat)
  | bToHigh (i : Nat)

def boundTicks (R : Row) : Family→Nat
  | .two => R.lows
  | .mid => 202660
  | .aMed _ => R.aMed
  | .bMed _ => R.bMed
  | .aNear _ => R.aNear
  | .bNear _ => R.bNear
  | .aToHigh _ => R.aHigh
  | .bToHigh _ => R.bHigh

structure Annotation where
  arc : Arc Nat
  kind : Family

structure Knowledge where
  aboveA : List Nat
  aboveB : List Nat
  underA : Option Nat
  underB : Option Nat

def pair (e : Arc Nat) (u v : Nat) : Prop :=
  (e.src=u ∧ e.dst=v) ∨ (e.src=v ∧ e.dst=u)

instance (e : Arc Nat) (u v : Nat) : Decidable (pair e u v) := by unfold pair; infer_instance

def Safe (E : Knowledge) (q : Annotation) : Prop :=
  match q.kind with
  | .two => pair q.arc 0 1
  | .mid => Middle q.arc.src ∧ Middle q.arc.dst
  | .aMed i => Middle i ∧ pair q.arc 0 i
  | .bMed i => Middle i ∧ pair q.arc 1 i
  | .aNear i => Middle i ∧ pair q.arc 0 i ∧ E.underA=some i
  | .bNear i => Middle i ∧ pair q.arc 1 i ∧ E.underB=some i
  | .aToHigh i => Middle i ∧ pair q.arc i 6 ∧ i∈E.aboveA
  | .bToHigh i => Middle i ∧ pair q.arc i 6 ∧ i∈E.aboveB

instance (E : Knowledge) (q : Annotation) : Decidable (Safe E q) := by
  rcases q with ⟨a,k⟩
  cases k <;> unfold Safe Middle <;> infer_instance

structure Usable (R : Row) (m : Nat→ℝ) (K : Knowledge) : Prop where
  upA : ∀ i∈K.aboveA,(R.aCut:ℝ)≤m i
  upB : ∀ i∈K.aboveB,(R.bCut:ℝ)≤m i
  downA : ∀ (i : Nat),K.underA=some i → m i≤(R.aCut:ℝ)
  downB : ∀ (i : Nat),K.underB=some i → m i≤(R.bCut:ℝ)

def trialA (i : Nat) : Knowledge := ⟨[],[],some i,none⟩
def trialB (i : Nat) : Knowledge := ⟨[],[],none,some i⟩
def learned (A B : List Nat) : Knowledge := ⟨A,B,none,none⟩

private theorem swap_bound {m : Nat→ℝ} {e : Arc Nat} {u v : Nat} {n : ℝ} (h : pair e u v)
    (L : n≤angle (radius m u) (radius m v)) :
    n≤angle (radius m e.src) (radius m e.dst) := by
  rcases h with ⟨A,B⟩ | ⟨A,B⟩
  · rwa [A,B]
  · rw [A,B,angle_symm (radius m v) (radius m u)]
    exact L

def realize (R : Row) (a : Annotation) : TickEdge := ⟨a.arc,boundTicks R a.kind⟩

theorem annotation_sound {R : Row} {m θ : Nat→ℝ} {E : Knowledge}
    (P : Projection m θ) (G : Ready R) (B : region R m) (T : Usable R m E)
    (p : Annotation) (H : Safe E p) :
    ((realize R p).k:ℝ)*oneTick≤angle (radius m p.arc.src) (radius m p.arc.dst) := by
  rcases p with ⟨e,k⟩
  cases k with
  | two => exact swap_bound H (low_angle P G B)
  | mid => exact medium_lower P H.1 H.2
  | aMed i => exact swap_bound H.2 (small_medium P G B H.1)
  | bMed i => exact swap_bound H.2 (large_medium P G B H.1)
  | aNear i => exact swap_bound H.2.1 (if_near_smaller P G B H.1 (T.downA i H.2.2))
  | bNear i => exact swap_bound H.2.1 (if_near_larger P G B H.1 (T.downB i H.2.2))
  | aToHigh i => exact swap_bound H.2.1 (refined_a_high P G H.1 (T.upA i H.2.2))
  | bToHigh i => exact swap_bound H.2.1 (refined_b_high P G H.1 (T.upB i H.2.2))

structure Plan where
  start : Nat
  edges : List Annotation

def valid (R : Row) (E : Knowledge) (w : List Nat) (p : Plan) : Bool :=
  closes w p.start (p.edges.map (realize R)) && p.edges.all (fun e=>decide (Safe E e))

theorem plan_sound {R : Row} {m θ : Nat→ℝ} {E : Knowledge} {w : List Nat} {p : Plan}
    (P : Projection m θ) (G : Ready R) (B : region R m) (T : Usable R m E)
    (W : w.Pairwise (fun a b=>θ a≤θ b)) (H : valid R E w p=true) : False := by
  have F := Bool.and_eq_true_iff.mp H
  apply positive_cycle_absurd P W F.1
  intro e HH
  obtain ⟨a,A,rfl⟩ := List.mem_map.mp HH
  exact annotation_sound P G B T a (of_decide_eq_true (List.all_eq_true.mp F.2 a A))

theorem learns_near_a {R : Row} {m θ : Nat→ℝ} {w : List Nat} {p : Plan} {i : Nat}
    (P : Projection m θ) (G : Ready R) (B : region R m)
    (W : w.Pairwise (fun a b=>θ a≤θ b)) (H : valid R (trialA i) w p=true) :
    (R.aCut:ℝ)≤m i := by
  by_contra! C
  apply plan_sound P G B ?_ W H
  refine ⟨by simp [trialA],by simp [trialA],?_,by simp [trialA]⟩
  intro x E
  have Q : i=x := Option.some.inj E
  exact Q ▸ C.le

theorem learns_near_b {R : Row} {m θ : Nat→ℝ} {w : List Nat} {p : Plan} {i : Nat}
    (P : Projection m θ) (G : Ready R) (B : region R m)
    (W : w.Pairwise (fun a b=>θ a≤θ b)) (H : valid R (trialB i) w p=true) :
    (R.bCut:ℝ)≤m i := by
  by_contra! C
  apply plan_sound P G B ?_ W H
  refine ⟨by simp [trialB],by simp [trialB],by simp [trialB],?_⟩
  intro x E
  have Q : i=x := Option.some.inj E
  exact Q ▸ C.le

structure Program where
  word : List Nat
  refineA : List (Nat×Plan)
  refineB : List (Nat×Plan)
  endPlan : Plan

def programReady (R : Row) (p : Program) : Bool :=
  (p.refineA.all fun a => valid R (trialA a.1) p.word a.2) &&
  ((p.refineB.all fun b => valid R (trialB b.1) p.word b.2) &&
    valid R (learned (p.refineA.map Prod.fst) (p.refineB.map Prod.fst)) p.word p.endPlan)

theorem program_real_sound {R : Row} {p : Program} {m θ : Nat→ℝ}
    (P : Projection m θ) (G : Ready R) (B : region R m)
    (W : p.word.Pairwise (fun a b=>θ a≤θ b)) (H : programReady R p=true) : False := by
  have A := Bool.and_eq_true_iff.mp H
  have T := Bool.and_eq_true_iff.mp A.2
  apply plan_sound P G B ?_ W T.2
  refine ⟨?_,?_,by simp [learned],by simp [learned]⟩
  · intro i Hi
    obtain ⟨j,J,Q⟩ := List.mem_map.mp Hi
    have l := learns_near_a P G B W (List.all_eq_true.mp A.1 j J)
    exact Q ▸ l
  · intro i Hi
    obtain ⟨j,J,Q⟩ := List.mem_map.mp Hi
    have l := learns_near_b P G B W (List.all_eq_true.mp T.1 j J)
    exact Q ▸ l

end
end A023393LowProjection
#print axioms A023393LowProjection.learns_near_a
#print axioms A023393LowProjection.learns_near_b
#print axioms A023393LowProjection.program_real_sound
