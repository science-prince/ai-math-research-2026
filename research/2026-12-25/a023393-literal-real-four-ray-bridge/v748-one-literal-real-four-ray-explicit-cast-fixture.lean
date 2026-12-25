module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace A023393SignedClosureFixture

structure Edge (ι : Type) where
  origin : ι
  target : ι
  cost : Int

inductive Trace {ι : Type} : ι → ι → List (Edge ι) → Prop
  | nil (v : ι) : Trace v v []
  | cons (u v w : ι) (z : Int) {tail : List (Edge ι)} :
      Trace v w tail → Trace u w (⟨u,v,z⟩ :: tail)

def total {ι : Type} : List (Edge ι) → Int
  | [] => 0
  | e :: t => e.cost + total t

def scale (τ : ℝ) (z : Int) : ℝ := (z : ℝ) * τ

theorem scale_add (τ : ℝ) (x y : Int) :
    scale τ (x+y) = scale τ x + scale τ y := by
  unfold scale
  rw [Int.cast_add, add_mul]

theorem trace_bound {ι : Type} (τ : ℝ) (φ : ι → ℝ) {u v : ι}
    {es : List (Edge ι)} (tr : Trace u v es) :
    (∀ e, e ∈ es → scale τ e.cost ≤ φ e.target - φ e.origin) →
    scale τ (total es) ≤ φ v - φ u := by
  induction tr with
  | nil x => simp [total,scale]
  | @cons a b c k tail _ ih =>
    intro bound
    have h₀ := bound ⟨a,b,k⟩ (by simp)
    have h₁ := ih (fun e he => bound e (List.mem_cons_of_mem _ he))
    change scale τ k ≤ φ b - φ a at h₀
    simp only [total,scale_add]
    calc
      scale τ k + scale τ (total tail) ≤ (φ b - φ a) + (φ c - φ b) :=
        add_le_add h₀ h₁
      _ = φ c - φ a := by
        rw [add_comm (φ b - φ a) (φ c - φ b), sub_add_sub_cancel]

theorem closed_nonpos {ι : Type} {τ : ℝ} (τpos : 0 < τ) (φ : ι → ℝ)
    {u : ι} {es : List (Edge ι)} (tr : Trace u u es)
    (bound : ∀ e, e ∈ es → scale τ e.cost ≤ φ e.target - φ e.origin) :
    total es ≤ 0 := by
  have h := trace_bound τ φ tr bound
  rw [sub_self] at h
  apply le_of_not_gt
  intro p
  have q : (0 : ℝ) < (total es : ℝ) := Int.cast_pos.mpr p
  exact not_lt_of_ge h (show 0 < scale τ (total es) from mul_pos q τpos)

theorem positive_mix_impossible {x y : Int} (hx : x ≤ 0) (hy : y ≤ 0)
    {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (certificate : 0 < p*x+q*y) : False :=
  not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp hx)
    (mul_nonpos_of_nonneg_of_nonpos hq hy)) certificate

def signed (wrap : Bool) (w : Int) : Int := if wrap then w - 1000000 else w

theorem wrap_edge {φ ψ τ : ℝ} {p : Int} (wrap : Bool)
    (h : scale τ p ≤ (if wrap then scale τ 1000000 else 0) + ψ - φ) :
    scale τ (signed wrap p) ≤ ψ - φ := by
  cases wrap
  · simpa [signed] using h
  · change scale τ p ≤ scale τ 1000000 + ψ - φ at h
    change scale τ (p-1000000) ≤ ψ - φ
    have H : scale τ (p-1000000) = scale τ p - scale τ 1000000 := by
      unfold scale
      rw [Int.cast_sub,sub_mul]
    rw [H]
    apply sub_le_iff_le_add.mpr
    simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

def terminalPath {ι : Type} (c a ℓ b d e : ι) (early : Bool) (k : Fin 6 → Int) :
    List (Edge ι) :=
  [⟨c,a,k 0⟩,⟨a,ℓ,k 1⟩,⟨ℓ,b,k 2⟩,⟨b,d,k 3⟩,
    ⟨d,e,signed early (k 4)⟩,⟨e,c,signed (!early) (k 5)⟩]

theorem terminal_trace {ι : Type} (c a ℓ b d e : ι) (early : Bool) (k : Fin 6→Int) :
    Trace c c (terminalPath c a ℓ b d e early k) := by
  exact Trace.cons c a c (k 0) (Trace.cons a ℓ c (k 1) (Trace.cons ℓ b c (k 2)
    (Trace.cons b d c (k 3) (Trace.cons d e c (signed early (k 4))
    (Trace.cons e c c (signed (!early) (k 5)) (Trace.nil c))))))

theorem terminal_total {ι : Type} (c a ℓ b d e : ι) (early : Bool) (k : Fin 6→Int) :
    total (terminalPath c a ℓ b d e early k) =
      k 0+k 1+k 2+k 3+k 4+k 5-1000000 := by
  cases early <;> simp [terminalPath,total,signed,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

/-- Both actual early/late b seams: exactly one of the final two edges wraps. -/
theorem terminal_bound {ι : Type} {τ : ℝ} (τpos : 0 < τ) (φ : ι → ℝ)
    (c a ℓ b d e : ι) (early : Bool) (k : Fin 6→Int)
    (h₀ : scale τ (k 0) ≤ φ a - φ c)
    (h₁ : scale τ (k 1) ≤ φ ℓ - φ a)
    (h₂ : scale τ (k 2) ≤ φ b - φ ℓ)
    (h₃ : scale τ (k 3) ≤ φ d - φ b)
    (h₄ : scale τ (k 4) ≤ (if early then scale τ 1000000 else 0) + φ e - φ d)
    (h₅ : scale τ (k 5) ≤ (if !early then scale τ 1000000 else 0) + φ c - φ e) :
    k 0+k 1+k 2+k 3+k 4+k 5 ≤ 1000000 := by
  have allEdges : ∀ h, h ∈ terminalPath c a ℓ b d e early k →
      scale τ h.cost ≤ φ h.target - φ h.origin := by
    intro h H
    simp only [terminalPath,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact wrap_edge early h₄
    · exact wrap_edge (!early) h₅
  have h := closed_nonpos τpos φ (terminal_trace c a ℓ b d e early k) allEdges
  rw [terminal_total] at h
  exact sub_nonpos.mp h

/-- V713 actual rank words for the two residual normalized shapes. -/
def c14Early : List (Edge (Fin 14)) :=
  terminalPath 4 2 0 3 5 1 true (fun _ => 1)
def c14Late : List (Edge (Fin 14)) :=
  terminalPath 4 2 0 3 5 1 false (fun _ => 1)
def c17Early : List (Edge (Fin 14)) :=
  terminalPath 4 3 0 2 5 1 true (fun _ => 1)
def c17Late : List (Edge (Fin 14)) :=
  terminalPath 4 3 0 2 5 1 false (fun _ => 1)

theorem terminal_address_audit :
    (c14Early.map fun e => (e.origin.val,e.target.val,e.cost)) =
       [(4,2,1),(2,0,1),(0,3,1),(3,5,1),(5,1,-999999),(1,4,1)] ∧
    (c14Late.map fun e => (e.origin.val,e.target.val,e.cost)) =
       [(4,2,1),(2,0,1),(0,3,1),(3,5,1),(5,1,1),(1,4,-999999)] ∧
    (c17Early.map fun e => (e.origin.val,e.target.val,e.cost)) =
       [(4,3,1),(3,0,1),(0,2,1),(2,5,1),(5,1,-999999),(1,4,1)] ∧
    (c17Late.map fun e => (e.origin.val,e.target.val,e.cost)) =
       [(4,3,1),(3,0,1),(0,2,1),(2,5,1),(5,1,1),(1,4,-999999)] := by
  decide +kernel

end A023393SignedClosureFixture

#print axioms A023393SignedClosureFixture.trace_bound
#print axioms A023393SignedClosureFixture.closed_nonpos
#print axioms A023393SignedClosureFixture.positive_mix_impossible
#print axioms A023393SignedClosureFixture.wrap_edge
#print axioms A023393SignedClosureFixture.terminal_bound
#print axioms A023393SignedClosureFixture.terminal_address_audit

namespace A023393SignedPhaseGeometry
open A023393SignedClosureFixture

noncomputable section

def chordSq (x y z : ℝ) : ℝ := x^2 + y^2 - 2*x*y*z

def cosineCap (x y : ℝ) : ℝ := (x^2 + y^2 - 4)/(2*x*y)

def signedSeparation (x y δ : ℝ) : Prop :=
  4 ≤ chordSq x y (Real.cos δ) ∧ 4 ≤ chordSq x y (-Real.cos δ)

theorem separation_caps_cosine {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : 4 ≤ chordSq x y z) : z ≤ cosineCap x y := by
  unfold chordSq at h
  have h₀ : (4:ℝ) + (2*x*y)*z ≤ x^2+y^2 := (le_sub_iff_add_le).mp h
  have h₁ : (2*x*y)*z + 4 ≤ x^2+y^2 := by
    rwa [add_comm ((2*x*y)*z) 4]
  have h₂ : (2*x*y)*z ≤ x^2+y^2-4 := (le_sub_iff_add_le).mpr h₁
  unfold cosineCap
  apply (le_div_iff₀ (mul_pos (mul_pos zero_lt_two hx) hy)).mpr
  rw [mul_comm z (2*x*y)]
  exact h₂

/-- A certified angle is a lower bound for both directed lengths of this pair. -/
theorem two_directed_bounds {x y d α : ℝ} (hx : 0 < x) (hy : 0 < y)
    (D : d ∈ Set.Icc 0 Real.pi) (A : α ∈ Set.Icc 0 Real.pi)
    (H : signedSeparation x y d) (C : cosineCap x y ≤ Real.cos α) :
    α ≤ d ∧ α ≤ Real.pi-d := by
  have X : Real.cos d ≤ Real.cos α := (separation_caps_cosine hx hy H.1).trans C
  have Z : Real.pi-d ∈ Set.Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr D.2, sub_le_self _ D.1⟩
  have Y : Real.cos (Real.pi-d) ≤ Real.cos α := by
    rw [Real.cos_pi_sub]
    exact (separation_caps_cosine hx hy H.2).trans C
  exact ⟨(Real.strictAntiOn_cos.le_iff_ge D A).mp X,
    (Real.strictAntiOn_cos.le_iff_ge Z A).mp Y⟩

/-- Physical pair inequalities transfer to a signed tick edge. -/
theorem actual_phase_edge {x y φ ψ τ : ℝ} {n : Int}
    (hπ : scale τ 1000000=Real.pi) (hx : 0 < x) (hy : 0 < y)
    (P : φ ∈ Set.Icc 0 Real.pi) (Q : ψ ∈ Set.Icc 0 Real.pi)
    (wrap : Bool) (order : if wrap then ψ ≤ φ else φ ≤ ψ)
    (H : signedSeparation x y (ψ-φ))
    (K : scale τ n ∈ Set.Icc 0 Real.pi)
    (C : cosineCap x y ≤ Real.cos (scale τ n)) :
    scale τ (signed wrap n) ≤ ψ-φ := by
  cases wrap
  · change φ ≤ ψ at order
    change scale τ n ≤ ψ-φ
    have b : ψ-φ ∈ Set.Icc 0 Real.pi :=
      ⟨sub_nonneg.mpr order,(sub_le_self _ P.1).trans Q.2⟩
    exact (two_directed_bounds hx hy b K H C).1
  · change ψ ≤ φ at order
    have b : φ-ψ ∈ Set.Icc 0 Real.pi :=
      ⟨sub_nonneg.mpr order,(sub_le_self _ Q.1).trans P.2⟩
    have hc : Real.cos (ψ-φ)=Real.cos (φ-ψ) := by
      rw [← neg_sub φ ψ,Real.cos_neg]
    have J : signedSeparation x y (φ-ψ) := by
      unfold signedSeparation at H ⊢
      simpa only [hc] using H
    have h := (two_directed_bounds hx hy b K J C).2
    apply wrap_edge true
    change scale τ n ≤ scale τ 1000000 + ψ - φ
    rw [hπ]
    simpa only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc] using h

structure PhaseFrame {ι : Type} (r θ : ι → ℝ) : Prop where
  posRadius : ∀ i, 0 < r i
  phaseRange : ∀ i, θ i ∈ Set.Icc 0 Real.pi
  pairSeparation : ∀ i j, i ≠ j → signedSeparation (r i) (r j) (θ j-θ i)

/-- Exact physical cycle transfer. Each integer cosine certificate is an explicit premise. -/
theorem closed_physical_cycle {ι : Type} {r θ : ι → ℝ} (F : PhaseFrame r θ)
    {τ : ℝ} (Tpos : 0 < τ) (hπ : scale τ 1000000=Real.pi)
    {u : ι} {es : List (Edge ι)} (tr : Trace u u es)
    (cert : ∀ e, e ∈ es → ∃ (n : Int) (wrap : Bool),
      e.cost=signed wrap n ∧ e.origin≠e.target ∧
      (if wrap then θ e.target≤θ e.origin else θ e.origin≤θ e.target) ∧
      (scale τ n ∈ Set.Icc 0 Real.pi) ∧
      cosineCap (r e.origin) (r e.target) ≤ Real.cos (scale τ n)) :
    total es≤0 := by
  apply closed_nonpos Tpos θ tr
  intro e he
  obtain ⟨n,b,E,N,O,K,C⟩ := cert e he
  rw [E]
  exact actual_phase_edge hπ (F.posRadius _) (F.posRadius _)
    (F.phaseRange _) (F.phaseRange _) b O (F.pairSeparation _ _ N) K C

end
end A023393SignedPhaseGeometry

#print axioms A023393SignedPhaseGeometry.separation_caps_cosine
#print axioms A023393SignedPhaseGeometry.two_directed_bounds
#print axioms A023393SignedPhaseGeometry.actual_phase_edge
#print axioms A023393SignedPhaseGeometry.closed_physical_cycle


namespace A023393FourRaySexticFixture

/- Exact V736 record SHA256 198bf42422fb4196ae94325c7f3da37950a0f0f212c2458d8065c4932e5ecc54.
   This fixture checks only the literal integer gate data and finite vertex indexing. -/

def angleDen : Int := 1000000000000000
def lowerPolyDen : Int := 720 * angleDen^6

def lowerPolyNum (k : Nat) : Int :=
  let n : Int := 3141592654 * Int.ofNat k
  lowerPolyDen - 360*n^2*angleDen^4 + 30*n^4*angleDen^2 - n^6

def goodGate (num den : Int) (k : Nat) : Bool :=
  decide (0 ≤ num ∧ 0 < den ∧ k ≤ 500000) &&
    (if k = 500000 then decide (num = 0)
     else decide (num * lowerPolyDen ≤ den * lowerPolyNum k))

theorem gate_reflects_exact (num den : Int) (k : Nat) (h : goodGate num den k = true) :
    0 ≤ num ∧ 0 < den ∧ k ≤ 500000 ∧
     ((k = 500000 ∧ num = 0) ∨
      (k ≠ 500000 ∧ num * lowerPolyDen ≤ den * lowerPolyNum k)) := by
  unfold goodGate at h
  have H := Bool.and_eq_true_iff.mp h
  have K : 0 ≤ num ∧ 0 < den ∧ k ≤ 500000 := of_decide_eq_true H.1
  refine ⟨K.1, K.2.1, K.2.2, ?_⟩
  by_cases e : k = 500000
  · exact Or.inl ⟨e, of_decide_eq_true (by simpa only [if_pos e] using H.2)⟩
  · exact Or.inr ⟨e, of_decide_eq_true (by simpa only [if_neg e] using H.2)⟩

def goodRoot (p z : Nat) : Bool :=
  decide (0 < z ∧ z^2 ≤ p*1000000^2 ∧ p*1000000^2 < (z+1)^2)

structure Row where
  p : Nat
  q : Nat
  x : Nat
  y : Nat
  rootA : Nat
  rootB : Nat
  gateA : Nat
  gateM : Nat
  gateB : Nat
  gateL : Nat

def jointTicks (r : Row) : Nat := r.gateA+r.gateM+r.gateB+r.gateL

def rowGood (r : Row) : Bool :=
  let p : Int := Int.ofNat r.p
  let q : Int := Int.ofNat r.q
  let x : Int := Int.ofNat r.x
  let y : Int := Int.ofNat r.y
  goodRoot r.p r.rootA && goodRoot r.q r.rootB &&
  goodGate ((p+x^2-4000000)*1000000) (2*x*Int.ofNat r.rootA) r.gateA &&
  goodGate (x^2+y^2-4000000) (2*x*y) r.gateM &&
  goodGate ((q+y^2-4000000)*1000000) (2*y*Int.ofNat r.rootB) r.gateB &&
  goodGate (p+q-4000000) 3720000 r.gateL &&
  decide (1000000 < jointTicks r)

def table : List Row := [
  ⟨1440000, 2560000, 2613, 3113, 1200000000, 1600000000, 261745, 220507, 189332, 500000⟩,
  ⟨1440000, 2560000, 2613, 3195, 1200000000, 1600000000, 261745, 214850, 171959, 500000⟩,
  ⟨1440000, 2560000, 3013, 3113, 1200000000, 1600000000, 142544, 211477, 189332, 500000⟩,
  ⟨1440000, 2560000, 3013, 3195, 1200000000, 1600000000, 142544, 208014, 171959, 500000⟩,
  ⟨1440000, 2890000, 2613, 3113, 1200000000, 1700000000, 261745, 220507, 199078, 471546⟩,
  ⟨1440000, 2890000, 2613, 3195, 1200000000, 1700000000, 261745, 214850, 184002, 471546⟩,
  ⟨1440000, 2890000, 3013, 3113, 1200000000, 1700000000, 142544, 211477, 199078, 471546⟩,
  ⟨1440000, 2890000, 3013, 3195, 1200000000, 1700000000, 142544, 208014, 184002, 471546⟩,
  ⟨1597500, 2402500, 2613, 3113, 1263922465, 1550000000, 266308, 220507, 183342, 500000⟩,
  ⟨1597500, 2402500, 2613, 3195, 1263922465, 1550000000, 266308, 214850, 164534, 500000⟩,
  ⟨1597500, 2402500, 3013, 3113, 1263922465, 1550000000, 159881, 211477, 183342, 500000⟩,
  ⟨1597500, 2402500, 3013, 3195, 1263922465, 1550000000, 159881, 208014, 164534, 500000⟩,
  ⟨2016400, 2402500, 2613, 3113, 1420000000, 1550000000, 273602, 220507, 183342, 463921⟩,
  ⟨2016400, 2402500, 2613, 3195, 1420000000, 1550000000, 273602, 214850, 164534, 463921⟩,
  ⟨2016400, 2402500, 3013, 3113, 1420000000, 1550000000, 188851, 211477, 183342, 463921⟩,
  ⟨2016400, 2402500, 3013, 3195, 1420000000, 1550000000, 188851, 208014, 164534, 463921⟩,
  ⟨2016400, 2890000, 2613, 3113, 1420000000, 1700000000, 273602, 220507, 199078, 421577⟩,
  ⟨2016400, 2890000, 2613, 3195, 1420000000, 1700000000, 273602, 214850, 184002, 421577⟩,
  ⟨2016400, 2890000, 3013, 3113, 1420000000, 1700000000, 188851, 211477, 199078, 421577⟩,
  ⟨2016400, 2890000, 3013, 3195, 1420000000, 1700000000, 188851, 208014, 184002, 421577⟩
]

def lowVertices : List (Nat × Nat) := [(1440000, 2560000), (1440000, 2890000), (1597500, 2402500), (2016400, 2402500), (2016400, 2890000)]

def expectedVertices : List (Nat × Nat × Nat × Nat) :=
  lowVertices.flatMap fun (p,q) =>
    [2613,3013].flatMap fun x => [3113,3195].map fun y => (p,q,x,y)

theorem exact_vertex_indexing :
    table.length = 20 ∧ table.map (fun r => (r.p,r.q,r.x,r.y)) = expectedVertices := by
  decide +kernel

theorem all_twenty_exact_integer_gates : table.all rowGood = true := by
  decide +kernel

theorem every_displayed_vertex (r : Row) (h : r ∈ table) : rowGood r = true :=
  List.all_eq_true.mp all_twenty_exact_integer_gates r h

theorem exact_minimum_sum :
    table.all (fun r => decide (1002444 ≤ jointTicks r)) = true ∧
    table.any (fun r => decide (jointTicks r = 1002444)) = true := by
  decide +kernel

end A023393FourRaySexticFixture

#print axioms A023393FourRaySexticFixture.gate_reflects_exact
#print axioms A023393FourRaySexticFixture.exact_vertex_indexing
#print axioms A023393FourRaySexticFixture.all_twenty_exact_integer_gates
#print axioms A023393FourRaySexticFixture.every_displayed_vertex
#print axioms A023393FourRaySexticFixture.exact_minimum_sum

namespace A023393Cos6
noncomputable section

theorem function_from_nonnegative_derivative {f fp : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (fp x) x) (h0 : f 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ fp x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hall : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hg : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hall.continuous.continuousOn hall.differentiableOn (by
      intro y hy
      rw [(hf y).deriv]
      exact hp y (interior_subset hy))
  have hi0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr le_rfl
  have hix : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hx
  have hs := hg hi0 hix hx
  rw [h0] at hs
  exact hs

theorem sin_cubic_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.sin y-(y-y^3/6)) (fp:=fun y => Real.cos y-(1-y^2/2)) ?_
    (by simp) ?_ hx
  · intro y
    convert (Real.hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)) using 1
    all_goals first | rfl | ring
  · exact fun y _ => sub_nonneg.mpr (Real.one_sub_sq_div_two_le_cos (x:=y))

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (1-y^2/2+y^4/24)-Real.cos y) (fp:=fun y => Real.sin y-(y-y^3/6)) ?_
    (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_cubic_lower hy)

theorem sin_quintic_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => (y-y^3/6+y^5/120)-Real.sin y)
    (fp := fun y => (1-y^2/2+y^4/24)-Real.cos y) ?_ (by simp) ?_ hx
  · intro y
    convert (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
      ((hasDerivAt_pow 5 y).div_const 120)).sub (Real.hasDerivAt_sin y) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (cos_quartic_upper hy)

def P6 (x : ℝ) : ℝ := 1-x^2/2+x^4/24-x^6/720

theorem cos_sextic_lower {x : ℝ} (hx : 0 ≤ x) : P6 x ≤ Real.cos x := by
  apply sub_nonneg.mp
  refine function_from_nonnegative_derivative
    (f := fun y => Real.cos y-P6 y)
    (fp := fun y => (y-y^3/6+y^5/120)-Real.sin y) ?_ (by simp [P6]) ?_ hx
  · intro y
    convert (Real.hasDerivAt_cos y).sub ((((hasDerivAt_const y (1:ℝ)).sub
      ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 6 y).div_const 720)) using 1
    all_goals first | rfl | ring
  · exact fun y hy => sub_nonneg.mpr (sin_quintic_upper hy)

theorem P6_derivative (x : ℝ) : HasDerivAt P6 (-x+x^3/6-x^5/120) x := by
  unfold P6
  convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
    ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720) using 1
  all_goals first | rfl | ring

theorem P6_antitone : AntitoneOn P6 (Set.Ici 0) := by
  have h : Differentiable ℝ P6 := fun x => (P6_derivative x).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuous.continuousOn h.differentiableOn ?_
  intro x hx
  rw [(P6_derivative x).deriv]
  have h₀ : x ∈ Set.Ici (0:ℝ) := interior_subset hx
  have hx₀ : 0 ≤ x := h₀
  have hq : 0 ≤ x * ((x^2-10)^2+20) :=
    mul_nonneg hx₀ (by nlinarith only [sq_nonneg (x^2-10)])
  nlinarith only [hq]

end
end A023393Cos6
namespace A023393AngleTick6
noncomputable section
def gamma (k : ℕ) : ℝ := A023393Cos6.P6 ((k:ℝ)*(3141592654/1000000000000000))

theorem tick_cosine (k : ℕ) : gamma k ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  let x : ℝ := (k:ℝ)*(3141592654/1000000000000000)
  let d : ℝ := (k:ℝ)*Real.pi/1000000
  have hp : Real.pi < (3141592654/1000000000 : ℝ) := by
    have ha := Real.pi_lt_d20
    linarith only [ha]
  have hd : d ≤ x := by
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hm := mul_nonneg hk (show 0 ≤ (3141592654/1000000000 : ℝ)-Real.pi by linarith only [hp])
    dsimp only [d,x]
    nlinarith only [hm]
  have hd0 : 0 ≤ d := by
    dsimp only [d]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
  have hxd : x ∈ Set.Ici (0:ℝ) := hd0.trans hd
  have hdd : d ∈ Set.Ici (0:ℝ) := hd0
  calc
    gamma k ≤ A023393Cos6.P6 d := A023393Cos6.P6_antitone hdd hxd hd
    _ ≤ _ := A023393Cos6.cos_sextic_lower hd0

end
end A023393AngleTick6

namespace A023393LiteralRealGateBridge
open A023393FourRaySexticFixture
open A023393SignedClosureFixture
open A023393SignedPhaseGeometry
noncomputable section

private theorem cast_intOfNat_real (k : Nat) :
    ((Int.ofNat k : Int) : ℝ) = (k : ℝ) :=
  Int.cast_natCast k

theorem rational_polynomial_identity (k : Nat) :
    ((lowerPolyNum k : Int) : ℝ) / ((lowerPolyDen : Int) : ℝ) =
      A023393AngleTick6.gamma k := by
  unfold lowerPolyNum lowerPolyDen angleDen A023393AngleTick6.gamma A023393Cos6.P6
  push_cast
  simp only [cast_intOfNat_real]
  ring

theorem exact_integer_gate_cosine {a d : Int} {k : Nat} (C : goodGate a d k = true) :
    (a:ℝ)/(d:ℝ) ≤ Real.cos ((k:ℝ)*Real.pi/1000000) := by
  have H := gate_reflects_exact a d k C
  have D : (0:ℝ) < (d:ℝ) := Int.cast_pos.mpr H.2.1
  rcases H.2.2.2 with ⟨K,Z⟩ | ⟨_,bound⟩
  · subst k
    subst a
    have R : ((500000:Nat):ℝ) * Real.pi / 1000000 = Real.pi / 2 := by
      have J : ((500000:Nat):ℝ) = (500000:ℝ) := by norm_num
      rw [J]
      ring
    rw [R, Real.cos_pi_div_two]
    norm_num
  · have E : (0:ℝ) < (lowerPolyDen:ℝ) := Int.cast_pos.mpr (by decide +kernel)
    have hc : (a:ℝ)*(lowerPolyDen:ℝ) ≤ (d:ℝ)*(lowerPolyNum k:ℝ) := by
      exact_mod_cast bound
    calc
      (a:ℝ)/(d:ℝ) ≤ (lowerPolyNum k:ℝ)/(lowerPolyDen:ℝ) :=
        (div_le_div_iff₀ D E).mpr (by simpa only [mul_comm (d:ℝ)] using hc)
      _ = A023393AngleTick6.gamma k := rational_polynomial_identity k
      _ ≤ _ := A023393AngleTick6.tick_cosine k

def oneTick : ℝ := Real.pi/1000000

theorem oneTick_pos : 0 < oneTick := div_pos Real.pi_pos (by norm_num)

theorem oneTurn : scale oneTick 1000000=Real.pi := by
  have H : ((1000000:Int):ℝ) = (1000000:ℝ) := by norm_num
  unfold scale oneTick
  rw [H]
  ring

theorem gate_scaled_cosine {a d : Int} {k : Nat} (C : goodGate a d k = true) :
    (a:ℝ)/(d:ℝ) ≤ Real.cos (scale oneTick (Int.ofNat k)) := by
  simpa only [scale, oneTick, cast_intOfNat_real, mul_div_assoc] using exact_integer_gate_cosine C

theorem tick_range {k : Nat} (H : k≤500000) : scale oneTick (Int.ofNat k) ∈ Set.Icc 0 Real.pi := by
  have kn : (0:ℝ)≤((Int.ofNat k : Int):ℝ) := by
    rw [cast_intOfNat_real]
    exact Nat.cast_nonneg k
  have ku : ((Int.ofNat k : Int):ℝ) ≤ ((1000000:Int):ℝ) := by
    have T : k≤1000000 := H.trans (by decide +kernel)
    have J : ((1000000:Int):ℝ) = ((1000000:Nat):ℝ) := by norm_num
    rw [cast_intOfNat_real,J]
    exact Nat.cast_le.mpr T
  exact ⟨mul_nonneg kn oneTick_pos.le, (mul_le_mul_of_nonneg_right ku oneTick_pos.le).trans_eq oneTurn⟩

def literalRadius (i : Fin 4) : ℝ :=
  ([1420/1000,3013/1000,3195/1000,1700/1000] : List ℝ).get i

private theorem literalRadius0 : literalRadius 0 = (1420/1000:ℝ) := rfl
private theorem literalRadius1 : literalRadius 1 = (3013/1000:ℝ) := rfl
private theorem literalRadius2 : literalRadius 2 = (3195/1000:ℝ) := rfl
private theorem literalRadius3 : literalRadius 3 = (1700/1000:ℝ) := rfl

def literalCycle : List (Edge (Fin 4)) :=
  [⟨0,1,188851⟩,⟨1,2,208014⟩,⟨2,3,184002⟩,⟨3,0,-578423⟩]

theorem literal_trace : Trace (0:Fin 4) 0 literalCycle :=
  Trace.cons 0 1 0 188851 (Trace.cons 1 2 0 208014 (Trace.cons 2 3 0 184002
    (Trace.cons 3 0 0 (-578423) (Trace.nil 0))))

/-- One actual four-radius tuple (the tight V736 numerical row), not a continuous leaf. -/
theorem literal_real_cycle_excluded {θ : Fin 4→ℝ} (F : PhaseFrame literalRadius θ)
    (o₀ : θ 0≤θ 1) (o₁ : θ 1≤θ 2) (o₂ : θ 2≤θ 3) : False := by
  have Q₀ : cosineCap (literalRadius 0) (literalRadius 1) ≤ Real.cos (scale oneTick 188851) := by
    have h : goodGate 7094569000000 8556920000000 188851 = true := by decide +kernel
    apply le_trans ?_ (gate_scaled_cosine h)
    norm_num [cosineCap,literalRadius0,literalRadius1]
  have Q₁ : cosineCap (literalRadius 1) (literalRadius 2) ≤ Real.cos (scale oneTick 208014) := by
    have h : goodGate 15286194 19253070 208014 = true := by decide +kernel
    apply le_trans ?_ (gate_scaled_cosine h)
    norm_num [cosineCap,literalRadius1,literalRadius2]
  have Q₂ : cosineCap (literalRadius 2) (literalRadius 3) ≤ Real.cos (scale oneTick 184002) := by
    have h : goodGate 9098025000000 10863000000000 184002 = true := by decide +kernel
    apply le_trans ?_ (gate_scaled_cosine h)
    norm_num [cosineCap,literalRadius2,literalRadius3]
  have Q₃ : cosineCap (literalRadius 3) (literalRadius 0) ≤ Real.cos (scale oneTick 421577) := by
    have h : goodGate 906400 3720000 421577 = true := by decide +kernel
    apply le_trans ?_ (gate_scaled_cosine h)
    norm_num [cosineCap,literalRadius3,literalRadius0]
  have cert : ∀ e, e ∈ literalCycle → ∃ (n : Int) (wrap : Bool),
      e.cost=signed wrap n ∧ e.origin≠e.target ∧
      (if wrap then θ e.target≤θ e.origin else θ e.origin≤θ e.target) ∧
      (scale oneTick n ∈ Set.Icc 0 Real.pi) ∧
      cosineCap (literalRadius e.origin) (literalRadius e.target) ≤ Real.cos (scale oneTick n) := by
    intro e he
    simp only [literalCycle,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨188851,false,rfl,by decide +kernel,o₀,tick_range (k:=188851) (by decide +kernel),Q₀⟩
    · exact ⟨208014,false,rfl,by decide +kernel,o₁,tick_range (k:=208014) (by decide +kernel),Q₁⟩
    · exact ⟨184002,false,rfl,by decide +kernel,o₂,tick_range (k:=184002) (by decide +kernel),Q₂⟩
    · exact ⟨421577,true,rfl,by decide +kernel,(o₀.trans (o₁.trans o₂)),
        tick_range (k:=421577) (by decide +kernel),Q₃⟩
  have cap := closed_physical_cycle F oneTick_pos oneTurn literal_trace cert
  exact (not_lt_of_ge cap) (by decide +kernel)

end
end A023393LiteralRealGateBridge

#print axioms A023393Cos6.cos_sextic_lower
#print axioms A023393AngleTick6.tick_cosine
#print axioms A023393LiteralRealGateBridge.rational_polynomial_identity
#print axioms A023393LiteralRealGateBridge.exact_integer_gate_cosine
#print axioms A023393LiteralRealGateBridge.gate_scaled_cosine
#print axioms A023393LiteralRealGateBridge.literal_real_cycle_excluded
