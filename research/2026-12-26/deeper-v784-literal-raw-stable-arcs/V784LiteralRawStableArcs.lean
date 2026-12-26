import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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

namespace A023393FirstBandSexticCorpus
open A023393FourRaySexticFixture

abbrev Gate := Int × Int × Nat
def gateGood (r : Gate) : Bool :=
  goodGate r.1 r.2.1 r.2.2

/-- The deduplicated rational cosine-cap/tick table for V760's new leaves, using the V748 sextic bound. -/
def corpus : List Gate := [
  (25, 31, 201384),
  (101, 124, 197002),
  (131, 155, 179504),
  (235, 248, 103520),
  (761, 961, 209100),
  (817, 992, 191968),
  (3687, 4615, 205406),
  (6355, 8613, 235845),
  (13991, 17105, 195111),
  (17389, 17980, 81839),
  (38969, 45440, 171959),
  (50261, 63755, 210937),
  (54697, 69700, 212791),
  (57247, 67745, 179578),
  (67317, 79700, 179820),
  (85621, 105740, 199612),
  (121307, 144840, 184002),
  (136895, 161241, 177199),
  (145515, 184904, 211645),
  (210907, 264120, 205612),
  (217597, 276747, 212010),
  (267917, 318100, 181235),
  (269275, 318648, 179567),
  (275915, 295012, 115159),
  (282917, 338725, 185327),
  (348005, 364573, 96331),
  (357221, 421740, 178395),
  (362405, 459836, 211055),
  (545209, 637600, 173498),
  (553763, 606800, 134074),
  (669675, 950261, 251067),
  (674059, 855509, 211165),
  (740045, 961147, 220275),
  (768449, 904615, 176917),
  (797449, 938680, 176877),
  (849233, 1069615, 208014),
  (1238735, 1571612, 211015),
  (1354175, 1717244, 210818),
  (1365215, 1961492, 254955),
  (1390979, 1754600, 208642),
  (1391123, 2020720, 258298),
  (1637689, 1759720, 119239),
  (1710201, 1730599, 48920),
  (1801289, 2301289, 213825),
  (1827851, 2163080, 179586),
  (1836839, 2155164, 175209),
  (1941289, 2427200, 204935),
  (1984323, 2624323, 227088),
  (2006845, 2845557, 250830),
  (2080203, 2706197, 220912),
  (2086423, 2711423, 220507),
  (2157755, 2770651, 215833),
  (2172723, 2410400, 142544),
  (2192843, 2418400, 138568),
  (2322235, 2979141, 215473),
  (2364483, 2485600, 99777),
  (2557759, 3219495, 207753),
  (2600223, 3314300, 212895),
  (2714281, 3126519, 165310),
  (2791983, 3417700, 195680),
  (2804423, 3424300, 194541),
  (3134225, 3287183, 97485),
  (3477057, 3551432, 65258),
  (3703789, 4702700, 211329),
  (3842125, 4836196, 207757),
  (4145923, 5400200, 221383),
  (4267769, 6271200, 261745),
  (4330371, 5553496, 215342),
  (4912611, 6242936, 211680),
  (5044783, 5051433, 16334),
  (5104371, 6437704, 208576),
  (5136823, 5201823, 50372),
  (5137727, 6462420, 207462),
  (5208155, 5315451, 64064),
  (5682641, 6890400, 191333),
  (5909399, 6324735, 115997),
  (6423769, 6990160, 129019),
  (6484129, 7013360, 124449),
  (6517897, 8348535, 214850),
  (6999049, 7208240, 76873),
  (7078169, 9078169, 215375),
  (7138529, 9138529, 214634),
  (7225333, 9172845, 211277),
  (7365809, 9361391, 211721),
  (7384469, 9379469, 211477),
  (7395989, 9392461, 211406),
  (7598465, 9584353, 208622),
  (7628645, 9616163, 208353),
  (7638169, 9641600, 208930),
  (7653449, 9653449, 208611),
  (7672109, 9672091, 208401),
  (7886105, 9883367, 205934),
  (7968169, 10244200, 216323),
  (8213449, 9942400, 190552),
  (8250769, 9961600, 189332),
  (8543449, 10563800, 200145),
  (8580769, 10584200, 199078),
  (8678761, 10179200, 175025),
  (9008761, 10815400, 186646),
  (10008497, 11782705, 176950),
  (10111775, 10139628, 23598),
  (10222493, 12040085, 177181),
  (10246723, 10360200, 47155),
  (10267423, 10393620, 49653),
  (11705923, 12499080, 114006),
  (14688169, 18680600, 212004),
  (14750269, 18740860, 211599),
  (15241513, 19210888, 208319),
  (15301873, 19274648, 208054),
  (15323917, 19302308, 208051),
  (15325549, 19325540, 208506),
  (15669097, 16016535, 66421),
  (15816793, 19810232, 205671),
  (19641049, 23240360, 179524),
  (19678369, 23285240, 179540),
  (20489569, 24133160, 177192),
  (23130169, 25130169, 127851),
  (30789833, 31160808, 49166),
  (227000000, 12432920011, 493929),
  (859375000, 9328443427, 470458),
  (1254390625, 57148681677, 492759),
  (1269531250, 27985330281, 485330),
  (1625000000, 37298760033, 485900),
  (1718750000, 19049560559, 471063),
  (1840625000, 27985330281, 478846),
  (2539062500, 57148681677, 485627),
  (2722000000, 64178652707, 486267),
  (10330500000, 12626555347, 194995),
  (12630312000, 12786069391, 49735),
  (14868750000, 18096123101, 193051),
  (15751076000, 22023730599, 246340),
  (24752676000, 25395139799, 71752),
  (37960500000, 1826821113781, 493130),
  (55000000000, 629970073363, 471993),
  (78938000000, 1826821113781, 486013),
  (89401490000, 105621191181, 178744),
  (93469406250, 111329054189, 182802),
  (100245600000, 119104039493, 181576),
  (111193350000, 131737229063, 180162),
  (117800000000, 1889910220089, 479940),
  (136842300000, 196892242261, 255397),
  (149020875000, 181135791683, 192465),
  (165000000000, 1861180928503, 471564),
  (221560625000, 260269963443, 175831),
  (225443600000, 267776407629, 181431),
  (275554500000, 324624664889, 177301),
  (324132800000, 342922539047, 105859),
  (328662000000, 420871317781, 214755),
  (352632000000, 434001720659, 198098),
  (354187000000, 434839831481, 196998),
  (372020000000, 444338420797, 184164),
  (386584000000, 474738636289, 197115),
  (390514650000, 498022924927, 213109),
  (419278650000, 513560314553, 195957),
  (421144650000, 514552062827, 194823),
  (442544250000, 525791876599, 181571),
  (491222250000, 617886595529, 207468),
  (635566900000, 681097963183, 117047),
  (641602900000, 683358494093, 111849),
  (966571125000, 1227219718081, 211317),
  (1038481125000, 1265506692359, 193636),
  (1096645125000, 1295647501897, 178760),
  (1122177875000, 1336984781351, 182944),
  (3946124000000, 5054372830879, 214844),
  (4233764000000, 5212059869081, 198214),
  (4466420000000, 5336196473623, 184304)
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem all_certified : corpus.all gateGood = true := by decide +kernel

theorem cardinality : corpus.length = 166 := by decide +kernel

theorem real_cosine_gate {r : Gate} (hr : r ∈ corpus) :
    (r.1 : ℝ) / (r.2.1 : ℝ) ≤ Real.cos ((r.2.2 : ℝ) * Real.pi / 1000000) := by
  have h : goodGate r.1 r.2.1 r.2.2 = true := (List.all_eq_true.mp all_certified) r hr
  exact A023393LiteralRealGateBridge.exact_integer_gate_cosine h

end A023393FirstBandSexticCorpus

#print axioms A023393FirstBandSexticCorpus.all_certified
#print axioms A023393FirstBandSexticCorpus.cardinality
#print axioms A023393FirstBandSexticCorpus.real_cosine_gate

open Set
set_option maxErrors 14

namespace A023393AffineEnvelope

theorem interval_endpoint_affine {f : ℝ → ℝ} {a b m k x : ℝ}
    (h : ConcaveOn ℝ (Icc a b) f)
    (hx : x ∈ Icc a b)
    (hl : m*a+k ≤ f a) (hu : m*b+k ≤ f b) :
    m*x+k ≤ f x := by
  have ab : a ≤ b := hx.1.trans hx.2
  rcases ab.eq_or_lt with e | g
  · have p : x = a := le_antisymm (hx.2.trans_eq e.symm) hx.1
    simpa only [p] using hl
  · let u : ℝ := (b-x)/(b-a)
    let v : ℝ := (x-a)/(b-a)
    have d : 0 < b-a := sub_pos.mpr g
    have up : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) d.le
    have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) d.le
    have s : u+v=1 := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have z : u*a + v*b = x := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have H := h.2 (show a ∈ Icc a b from ⟨le_rfl,ab⟩) (show b ∈ Icc a b from ⟨ab,le_rfl⟩) up vp s
    simp only [smul_eq_mul,z] at H
    have numer : u*(m*a+k)+v*(m*b+k) = m*x+k := by
      calc
        _ = m*(u*a+v*b)+k*(u+v) := by ring
        _ = _ := by rw [z,s,mul_one]
    rw [←numer]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl up)
      (mul_le_mul_of_nonneg_left hu vp)).trans H

theorem rectangle_endpoint_affine
    {f : ℝ → ℝ → ℝ} {a b c d A B C x y : ℝ}
    (h₁ : ∀ v ∈ Icc c d, ConcaveOn ℝ (Icc a b) (fun u => f u v))
    (h₂ : ∀ u ∈ Icc a b, ConcaveOn ℝ (Icc c d) (f u))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ac : A*a+B*c+C ≤ f a c) (bc : A*b+B*c+C ≤ f b c)
    (ad : A*a+B*d+C ≤ f a d) (bd : A*b+B*d+C ≤ f b d) :
    A*x+B*y+C ≤ f x y := by
  have cd : c ≤ d := hy.1.trans hy.2
  have lc : A*x+(B*c+C) ≤ f x c :=
    interval_endpoint_affine (h₁ c ⟨le_rfl,cd⟩) hx (by linarith [ac]) (by linarith [bc])
  have ld : A*x+(B*d+C) ≤ f x d :=
    interval_endpoint_affine (h₁ d ⟨cd,le_rfl⟩) hx (by linarith [ad]) (by linarith [bd])
  have H : B*y+(A*x+C) ≤ f x y :=
    interval_endpoint_affine (h₂ x hx) hy (by linarith [lc]) (by linarith [ld])
  linarith only [H]

theorem compose_concave_antitone {p g : ℝ → ℝ} {s t : Set ℝ}
    (h : ConvexOn ℝ s p) (G : ConcaveOn ℝ t g) (A : AntitoneOn g t)
    (hp : ∀ x ∈ s, p x ∈ t) :
    ConcaveOn ℝ s (fun x => g (p x)) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have m := G.1 (hp x hx) (hp y hy) hu hv huv
  have n := hp _ (h.1 hx hy hu hv huv)
  exact (G.2 (hp x hx) (hp y hy) hu hv huv).trans (A n m (h.2 hx hy hu hv huv))

private theorem positive_interp {x y u v : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : 0≤u) (hv : 0≤v) (s : u+v=1) : 0<u*x+v*y := by
  rcases hu.eq_or_lt with q | q
  · have vv : v=1 := by linarith
    simp [←q,vv,hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos q hx) (mul_nonneg hv hy.le)

theorem reciprocal_jensen {x y u v : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : 0≤u) (hv : 0≤v) (s : u+v=1) :
    1/(u*x+v*y) ≤ u/x+v/y := by
  have hp := positive_interp hx hy hu hv s
  have eq : u/x+v/y-1/(u*x+v*y) = (u*v*(x-y)^2)/(x*y*(u*x+v*y)) := by
    field_simp [hx.ne',hy.ne',hp.ne']
    linear_combination (x*y)*(u+v+1)*s
  have h : 0 ≤ (u*v*(x-y)^2)/(x*y*(u*x+v*y)) :=
    div_nonneg (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hx.le hy.le) hp.le)
  linarith only [eq,h]

noncomputable def cap (x y : ℝ) : ℝ := (x^2+y^2-4)/(2*x*y)

theorem cap_symm (x y : ℝ) : cap x y = cap y x := by
  have e : x^2+y^2-4=y^2+x^2-4 := by ring
  have d : 2*x*y=2*y*x := by ring
  unfold cap
  rw [e,d]

private theorem cap_split {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    cap x y = x/(2*y) + ((y^2-4)/(2*y))*(1/x) := by
  unfold cap
  field_simp [hx.ne',hy.ne']
  ring

theorem raw_cap_convex {y : ℝ} (hy2 : 2≤y) :
    ConvexOn ℝ (Ioi 0) (fun x => cap x y) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx z hz u v hu hv s
  have hx0 : 0<x := hx
  have hz0 : 0<z := hz
  have hy : 0<y := by linarith
  have p := positive_interp hx0 hz0 hu hv s
  let d : ℝ := (y^2-4)/(2*y)
  have hd : 0≤d := div_nonneg (by nlinarith [sq_nonneg (y-2)]) (by positivity)
  have H := reciprocal_jensen hx0 hz0 hu hv s
  simp only [smul_eq_mul]
  calc
    cap (u*x+v*z) y = (u*x+v*z)/(2*y)+d*(1/(u*x+v*z)) := cap_split p hy
    _ ≤ (u*x+v*z)/(2*y)+d*(u/x+v/z) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hd)
    _ = u*cap x y+v*cap z y := by
      rw [cap_split hx0 hy, cap_split hz0 hy]
      dsimp [d]
      ring

theorem raw_cap_in_unit {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hpos : 4 ≤ x^2+y^2) (habs : |x-y|≤2) :
    cap x y ∈ Icc (0:ℝ) 1 := by
  have D : 0<2*x*y := by positivity
  have e : (x-y)^2 ≤ (2:ℝ)^2 := sq_le_sq.mpr (by simpa using habs)
  refine ⟨div_nonneg (sub_nonneg.mpr hpos) D.le, ?_⟩
  exact (div_le_iff₀ D).mpr (by nlinarith only [e])


theorem raw_stable_angle_concave {s : Set ℝ} {y : ℝ} {g : ℝ → ℝ}
    (G : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (A : AntitoneOn g (Icc (0:ℝ) 1))
    (hy : 2≤y) (hs : Convex ℝ s)
    (raw : ∀ x ∈ s, 0<x ∧ 4≤x^2+y^2 ∧ |x-y|≤2) :
    ConcaveOn ℝ s (fun x => g (cap x y)) := by
  have h' : s ⊆ Ioi 0 := fun x hx => (raw x hx).1
  apply compose_concave_antitone ((raw_cap_convex hy).subset h' hs) G A
  intro x hx
  rcases raw x hx with ⟨a,b,c⟩
  exact raw_cap_in_unit a (by linarith) b c

theorem sqrt_concave_nonneg :
    ConcaveOn ℝ (Ici (0:ℝ)) Real.sqrt := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u v hu hv s
  have x0 : 0≤x := hx
  have y0 : 0≤y := hy
  have P : 0 ≤ u*x+v*y := add_nonneg (mul_nonneg hu x0) (mul_nonneg hv y0)
  have Q : 0 ≤ u*Real.sqrt x+v*Real.sqrt y :=
    add_nonneg (mul_nonneg hu (Real.sqrt_nonneg _)) (mul_nonneg hv (Real.sqrt_nonneg _))
  have E :
      (u+v)*(u*(Real.sqrt x)^2+v*(Real.sqrt y)^2)-(u*Real.sqrt x+v*Real.sqrt y)^2 =
      u*v*(Real.sqrt x-Real.sqrt y)^2 := by ring
  rw [s,one_mul,Real.sq_sqrt x0,Real.sq_sqrt y0] at E
  have Z := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Real.sqrt x-Real.sqrt y))
  simp only [smul_eq_mul]
  exact (Real.le_sqrt Q P).mpr (by linarith only [E,Z])

theorem compose_convex_antitone {p g : ℝ → ℝ} {s t : Set ℝ}
    (h : ConcaveOn ℝ s p) (G : ConvexOn ℝ t g) (A : AntitoneOn g t)
    (hp : ∀ x ∈ s, p x ∈ t) :
    ConvexOn ℝ s (fun x => g (p x)) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have m := G.1 (hp x hx) (hp y hy) hu hv huv
  have n := hp _ (h.1 hx hy hu hv huv)
  exact (A m n (h.2 hx hy hu hv huv)).trans (G.2 (hp x hx) (hp y hy) hu hv huv)

theorem raw_cap_antitone_left {y : ℝ} (hy : 2≤y) :
    AntitoneOn (fun x => cap x y) (Ioc 0 (Real.sqrt (y^2-4))) := by
  have y0 : 0<y := by linarith only [hy]
  have r0 : 0≤y^2-4 := by nlinarith [sq_nonneg (y-2)]
  intro x hx z hz h
  have px : 0<x := hx.1
  have pz : 0<z := hz.1
  have b : x*z ≤ y^2-4 := by
    have j := mul_le_mul h hz.2 pz.le pz.le
    have k := mul_le_mul_of_nonneg_right hz.2 (Real.sqrt_nonneg (y^2-4))
    have sqr := Real.sq_sqrt r0
    nlinarith only [j,k,sqr]
  have E : cap x y - cap z y = ((z-x)*(y^2-4-x*z))/(2*y*x*z) := by
    unfold cap
    field_simp [px.ne',pz.ne',y0.ne']
    ring
  have q : 0≤((z-x)*(y^2-4-x*z))/(2*y*x*z) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)) (by positivity)
  linarith only [E,q]

theorem low_square_cap_convex {s : Set ℝ} {y : ℝ} (hy : 2≤y)
    (hs : Convex ℝ s) (H : ∀ p ∈ s, 0<p ∧ p≤y^2-4) :
    ConvexOn ℝ s (fun p => cap (Real.sqrt p) y) := by
  have h₀ : s ⊆ Ici (0:ℝ) := fun p hp => (H p hp).1.le
  have h₁ : Ioc 0 (Real.sqrt (y^2-4)) ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  have A := (raw_cap_convex hy).subset h₁ (convex_Ioc _ _)
  apply compose_convex_antitone (sqrt_concave_nonneg.subset h₀ hs) A (raw_cap_antitone_left hy)
  intro p hp
  exact ⟨Real.sqrt_pos.2 (H p hp).1,Real.sqrt_le_sqrt (H p hp).2⟩

theorem low_square_angle_concave {s : Set ℝ} {y : ℝ} {g : ℝ → ℝ}
    (G : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (A : AntitoneOn g (Icc (0:ℝ) 1))
    (hy : 2≤y) (hs : Convex ℝ s)
    (H : ∀ p ∈ s, 0<p ∧ p≤y^2-4 ∧ 4≤p+y^2 ∧ |Real.sqrt p-y|≤2) :
    ConcaveOn ℝ s (fun p => g (cap (Real.sqrt p) y)) := by
  apply compose_concave_antitone (low_square_cap_convex hy hs (fun p hp => ⟨(H p hp).1,(H p hp).2.1⟩)) G A
  intro p hp
  rcases H p hp with ⟨p0,_p1,hpos,hab⟩
  exact raw_cap_in_unit (Real.sqrt_pos.2 p0) (by linarith) (by simpa only [Real.sq_sqrt p0.le] using hpos) hab


end A023393AffineEnvelope
#print axioms A023393AffineEnvelope.interval_endpoint_affine
#print axioms A023393AffineEnvelope.rectangle_endpoint_affine
#print axioms A023393AffineEnvelope.compose_concave_antitone
#print axioms A023393AffineEnvelope.reciprocal_jensen
#print axioms A023393AffineEnvelope.raw_stable_angle_concave

#print axioms A023393AffineEnvelope.sqrt_concave_nonneg
#print axioms A023393AffineEnvelope.raw_cap_antitone_left
#print axioms A023393AffineEnvelope.low_square_cap_convex
#print axioms A023393AffineEnvelope.low_square_angle_concave


namespace A023393AffineEnvelope

theorem cap_mono_right_sorted {x y Y : ℝ} (xpos : 0<x) (hxy : x≤y) (hyY : y≤Y) :
    cap x y≤cap x Y := by
  have y0 := xpos.trans_le hxy
  have Y0 := y0.trans_le hyY
  have q : x^2≤y*Y := by
    have m := mul_le_mul hxy (hxy.trans hyY) xpos.le y0.le
    simpa only [pow_two] using m
  have E : cap x Y-cap x y = ((Y-y)*(y*Y+4-x^2))/(2*x*y*Y) := by
    unfold cap
    field_simp [xpos.ne',y0.ne',Y0.ne']
    ring
  have hn : 0≤y*Y+4-x^2 := by linarith only [q]
  have Z : 0≤((Y-y)*(y*Y+4-x^2))/(2*x*y*Y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hyY) hn) (by positivity)
  linarith only [E,Z]

theorem convex_cap_bounded_by_endpoints {a b x y : ℝ} (a0 : 0<a) (y2 : 2≤y)
    (hx : x∈Icc a b) : cap x y≤max (cap a y) (cap b y) := by
  have H := (raw_cap_convex y2).subset (show Icc a b⊆Ioi (0:ℝ) from
      fun u hu=>a0.trans_le hu.1) (convex_Icc _ _)
  have J : ConcaveOn ℝ (Icc a b) (fun u => -cap u y) := by
    refine ⟨H.1,?_⟩
    intro x hx z hz u v hu hv s
    have E := H.2 hx hz hu hv s
    simp only [smul_eq_mul] at E ⊢
    linarith only [E]
  let c := max (cap a y) (cap b y)
  have h := interval_endpoint_affine J (x:=x) (m:=0) (k:= -c) hx
    (by simpa only [zero_mul,zero_add] using neg_le_neg (le_max_left (cap a y) (cap b y)))
    (by simpa only [zero_mul,zero_add] using neg_le_neg (le_max_right (cap a y) (cap b y)))
  simp only [zero_mul,zero_add] at h
  exact neg_le_neg_iff.mp h

theorem flat_sorted_angle_bound {g : ℝ→ℝ} (anti : Antitone g) {a b x y U q : ℝ}
    (a0 : 0<a) (u2 : 2≤U) (hx : x∈Icc a b) (hxy : x≤y) (hU : y≤U)
    (q0 : 0≤q) (qA : cap a U≤q) (qB : cap b U≤q) :
    g q≤g (max 0 (cap x y)) := by
  apply anti
  exact max_le q0 ((cap_mono_right_sorted (a0.trans_le hx.1) hxy hU).trans
    ((convex_cap_bounded_by_endpoints a0 u2 hx).trans (max_le qA qB)))

private theorem raw_box_conditions {a b c d x y : ℝ}
    (A : 2≤a) (C : 2≤c) (B : b-c≤2) (D : d-a≤2)
    (hx : x∈Icc a b) (hy : y∈Icc c d) :
    0<x ∧ 0<y ∧ 4≤x^2+y^2 ∧ |x-y|≤2 := by
  have ex : 2≤x := A.trans hx.1
  have ey : 2≤y := C.trans hy.1
  have p : (2:ℝ)^2≤x^2 := (sq_le_sq₀ zero_le_two (zero_le_two.trans ex)).2 ex
  have q : (2:ℝ)^2≤y^2 := (sq_le_sq₀ zero_le_two (zero_le_two.trans ey)).2 ey
  refine ⟨zero_lt_two.trans_le ex, zero_lt_two.trans_le ey,by linarith only [p,q], ?_⟩
  apply abs_le.2
  exact ⟨by linarith only [hx.1,hy.2,D],by linarith only [hx.2,hy.1,B]⟩

theorem raw_stable_rectangle_clipped {g : ℝ→ℝ} (co : ConcaveOn ℝ (Icc (0:ℝ) 1) g)
    (anti : AntitoneOn g (Icc (0:ℝ) 1)) {a b c d A B C x y : ℝ}
    (a2 : 2≤a) (c2 : 2≤c) (gap1 : b-c≤2) (gap2 : d-a≤2)
    (hx : x∈Icc a b) (hy : y∈Icc c d)
    (h00 : A*a+B*c+C≤g (cap a c))
    (h01 : A*a+B*d+C≤g (cap a d))
    (h10 : A*b+B*c+C≤g (cap b c))
    (h11 : A*b+B*d+C≤g (cap b d)) :
    A*x+B*y+C≤g (max 0 (cap x y)) := by
  have C1 (v : ℝ) (hv : v∈Icc c d) : ConcaveOn ℝ (Icc a b) (fun u => g (cap u v)) := by
    apply raw_stable_angle_concave co anti (c2.trans hv.1) (convex_Icc _ _)
    intro u hu
    have J := raw_box_conditions a2 c2 gap1 gap2 hu hv
    exact ⟨J.1,J.2.2.1,J.2.2.2⟩
  have C2 (u : ℝ) (hu : u∈Icc a b) : ConcaveOn ℝ (Icc c d) (fun v => g (cap u v)) := by
    have J : ConcaveOn ℝ (Icc c d) (fun v => g (cap v u)) := by
      apply raw_stable_angle_concave co anti (a2.trans hu.1) (convex_Icc _ _)
      intro v hv
      have K := raw_box_conditions a2 c2 gap1 gap2 hu hv
      exact ⟨K.2.1,by simpa only [add_comm] using K.2.2.1,
        by simpa only [abs_sub_comm] using K.2.2.2⟩
    refine J.congr ?_
    intro v _
    exact congrArg g (cap_symm v u)
  have R := rectangle_endpoint_affine C1 C2 hx hy h00 h10 h01 h11
  have Z := raw_box_conditions a2 c2 gap1 gap2 hx hy
  have H := (raw_cap_in_unit Z.1 Z.2.1 Z.2.2.1 Z.2.2.2).1
  simpa only [max_eq_right H] using R

theorem p_box_from_affine_sides {f : ℝ→ℝ→ℝ} {a b c d x y A B C m₀ k₀ m₁ k₁ : ℝ}
    (h : ∀ y∈Icc c d, ConcaveOn ℝ (Icc a b) (fun p=>f p y))
    (hx : x∈Icc a b) (hy : y∈Icc c d)
    (lo : ∀ t∈Icc c d,m₀*t+k₀≤f a t)
    (hi : ∀ t∈Icc c d,m₁*t+k₁≤f b t)
    (h00 : A*a+B*c+C≤m₀*c+k₀)
    (h01 : A*a+B*d+C≤m₀*d+k₀)
    (h10 : A*b+B*c+C≤m₁*c+k₁)
    (h11 : A*b+B*d+C≤m₁*d+k₁) :
    A*x+B*y+C≤f x y := by
  have cy : c≤d := hy.1.trans hy.2
  have S1 := interval_endpoint_affine (concaveOn_const (0:ℝ) (convex_Icc c d))
    (x:=y) (m:=B-m₀) (k:=A*a+C-k₀) hy (by linarith only [h00]) (by linarith only [h01])
  have S2 := interval_endpoint_affine (concaveOn_const (0:ℝ) (convex_Icc c d))
    (x:=y) (m:=B-m₁) (k:=A*b+C-k₁) hy (by linarith only [h10]) (by linarith only [h11])
  have L : A*a+B*y+C≤f a y := (show A*a+B*y+C≤m₀*y+k₀ by linarith only [S1]).trans (lo y hy)
  have R : A*b+B*y+C≤f b y := (show A*b+B*y+C≤m₁*y+k₁ by linarith only [S2]).trans (hi y hy)
  have E := interval_endpoint_affine (h y hy) hx (m:=A) (k:=B*y+C)
    (by linarith only [L]) (by linarith only [R])
  linarith only [E]

end A023393AffineEnvelope
#print axioms A023393AffineEnvelope.cap_mono_right_sorted
#print axioms A023393AffineEnvelope.convex_cap_bounded_by_endpoints
#print axioms A023393AffineEnvelope.flat_sorted_angle_bound
#print axioms A023393AffineEnvelope.raw_stable_rectangle_clipped
#print axioms A023393AffineEnvelope.p_box_from_affine_sides
namespace A023393ExactArcEndpoints

theorem valid_flatten {α : Type} {pass : α→Bool} {blocks : List (List α)}
    (g : blocks.all (fun b=>b.all pass) = true) : blocks.flatten.all pass=true := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have s := Bool.and_eq_true_iff.mp g
    have sb : b.all pass=true := s.1
    rw [List.flatten_cons,List.all_append,sb,ih s.2]
    rfl

end A023393ExactArcEndpoints

namespace A023393RawArcInstantiation
open Set
open A023393AffineEnvelope
open A023393LiteralRealGateBridge
open A023393SignedClosureFixture
open A023393FourRaySexticFixture

noncomputable section

structure RawArc where
  cell : Nat
  src : Nat
  dst : Nat
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  u : Int
  v : Int
  w : Int
  den : Int
  k00 : Nat
  k01 : Nat
  k10 : Nat
  k11 : Nat

def rawQNum (p q : Nat) : Int := (p:Int)^2+(q:Int)^2-4000000
def rawQDen (p q : Nat) : Int := 2*(p:Int)*(q:Int)

def rawCorner (A : RawArc) (p q k : Nat) : Bool :=
  decide (A.u*(p:Int)+A.v*(q:Int)+A.w ≤ A.den*(k:Int)) && 
  if k=0 then true else goodGate (rawQNum p q) (rawQDen p q) k

def rawOK (A : RawArc) : Bool :=
  decide (0<A.den ∧ 2000≤A.x0 ∧ 2000≤A.y0 ∧ A.x0≤A.x1 ∧ A.y0≤A.y1
       ∧ A.x1≤A.y0+2000 ∧ A.y1≤A.x0+2000) &&
  (rawCorner A A.x0 A.y0 A.k00 && (rawCorner A A.x0 A.y1 A.k01 &&
   (rawCorner A A.x1 A.y0 A.k10 && rawCorner A A.x1 A.y1 A.k11)))

def μ (u : Nat) : ℝ := (u:ℝ)/1000
def α (a d : Int) : ℝ := (a:ℝ)*1000*oneTick/(d:ℝ)
def κ (a d : Int) : ℝ := (a:ℝ)*oneTick/(d:ℝ)

theorem cap_at_milli {p q : Nat} (hp : 0<p) (hq : 0<q) :
    cap (μ p) (μ q)=(rawQNum p q:ℝ)/(rawQDen p q:ℝ) := by
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  unfold cap μ rawQNum rawQDen
  push_cast
  field_simp [hp'.ne',hq'.ne']
  ring

theorem raw_corner_real (A : RawArc) {p q k : Nat} (hp : 0<p) (hq : 0<q)
    (hd : 0<A.den) (ok : rawCorner A p q k=true) :
    α A.u A.den*μ p+α A.v A.den*μ q+κ A.w A.den ≤ Real.arccos (cap (μ p) (μ q)) := by
  have H := Bool.and_eq_true_iff.mp ok
  have N : A.u*(p:Int)+A.v*(q:Int)+A.w≤A.den*(k:Int) := of_decide_eq_true H.1
  have D : 0<(A.den:ℝ) := Int.cast_pos.mpr hd
  have NR : (A.u:ℝ)*(p:ℝ)+(A.v:ℝ)*(q:ℝ)+(A.w:ℝ)≤(A.den:ℝ)*(k:ℝ) := by exact_mod_cast N
  have Q : ((A.u:ℝ)*(p:ℝ)+(A.v:ℝ)*(q:ℝ)+(A.w:ℝ))/(A.den:ℝ)≤(k:ℝ) := 
    (div_le_iff₀ D).2 (by simpa only [mul_comm (k:ℝ)] using NR)
  have Eq : α A.u A.den*μ p+α A.v A.den*μ q+κ A.w A.den =
      ((A.u:ℝ)*(p:ℝ)+(A.v:ℝ)*(q:ℝ)+(A.w:ℝ))/(A.den:ℝ)*oneTick := by
    unfold α κ μ
    ring
  rw [Eq]
  refine (mul_le_mul_of_nonneg_right Q oneTick_pos.le).trans ?_
  by_cases Z : k=0
  · subst k
    simp only [Nat.cast_zero,zero_mul]
    exact Real.arccos_nonneg _
  · have G : goodGate (rawQNum p q) (rawQDen p q) k=true := by
      simpa only [if_neg Z] using H.2
    have r := tick_range (gate_reflects_exact _ _ _ G).2.2.1
    have cos := gate_scaled_cosine G
    rw [←cap_at_milli hp hq] at cos
    have angle := Real.arccos_le_arccos cos
    rw [Real.arccos_cos r.1 r.2] at angle
    have M : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
    unfold scale at angle
    rw [M] at angle
    exact angle

theorem raw_arc_real (A : RawArc) (ok : rawOK A=true)
    (co : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos) {x y : ℝ}
    (hx : x∈Icc (μ A.x0) (μ A.x1)) (hy : y∈Icc (μ A.y0) (μ A.y1)) :
    α A.u A.den*x+α A.v A.den*y+κ A.w A.den≤Real.arccos (max 0 (cap x y)) := by
  have H := Bool.and_eq_true_iff.mp ok
  obtain ⟨d0,X0,Y0,X1,Y1,Gx,Gy⟩ := (of_decide_eq_true H.1 :
      0<A.den ∧ 2000≤A.x0 ∧ 2000≤A.y0 ∧ A.x0≤A.x1 ∧ A.y0≤A.y1
          ∧ A.x1≤A.y0+2000 ∧ A.y1≤A.x0+2000)
  have R1 := Bool.and_eq_true_iff.mp H.2
  have R2 := Bool.and_eq_true_iff.mp R1.2
  have R3 := Bool.and_eq_true_iff.mp R2.2
  have p0 : 0<A.x0 := (by decide : 0<2000).trans_le X0
  have q0 : 0<A.y0 := (by decide : 0<2000).trans_le Y0
  have p1 := p0.trans_le X1
  have q1 := q0.trans_le Y1
  have x2 : (2:ℝ)≤μ A.x0 := by
    have C : (2000:ℝ)≤(A.x0:ℝ) := by exact_mod_cast X0
    unfold μ
    linarith only [C]
  have y2 : (2:ℝ)≤μ A.y0 := by
    have C : (2000:ℝ)≤(A.y0:ℝ) := by exact_mod_cast Y0
    unfold μ
    linarith only [C]
  have Gx' : μ A.x1-μ A.y0≤2 := by
    have C : (A.x1:ℝ)≤(A.y0:ℝ)+2000 := by exact_mod_cast Gx
    unfold μ
    linarith only [C]
  have Gy' : μ A.y1-μ A.x0≤2 := by
    have C : (A.y1:ℝ)≤(A.x0:ℝ)+2000 := by exact_mod_cast Gy
    unfold μ
    linarith only [C]
  exact raw_stable_rectangle_clipped co (fun _ _ _ _ e=>Real.arccos_le_arccos e)
    x2 y2 Gx' Gy' hx hy
    (raw_corner_real A p0 q0 d0 R1.1) (raw_corner_real A p0 q1 d0 R2.1)
    (raw_corner_real A p1 q0 d0 R3.1) (raw_corner_real A p1 q1 d0 R3.2)

end
end A023393RawArcInstantiation
#print axioms A023393RawArcInstantiation.cap_at_milli
#print axioms A023393RawArcInstantiation.raw_corner_real
#print axioms A023393RawArcInstantiation.raw_arc_real
namespace A023393RawArcInstantiation
open Set
open A023393AffineEnvelope

noncomputable section

def block0 : List RawArc := [
  ⟨0,2,4,3013,3034,3013,3108,(-42238538022450000),(-50138665688034000),565444753133489922000,1333848569130000,215375,211680,214586,211015⟩,
  ⟨0,2,5,3013,3034,3113,3195,(-35442261979740000),(-54687791334330000),558974204917148790000,1333848569130000,211477,208014,210818,207462⟩,
  ⟨0,2,11,3013,3034,5013,5013,1498864692110940000,0,(-4516079317330262220000),1333848569130000,0,0,23598,23598⟩,
  ⟨0,3,4,3013,3107,3013,3108,(-44045382538080000),(-44143367382576000),552255388525719648000,1333848569130000,215375,211680,211721,208576⟩,
  ⟨0,4,9,3013,3108,5013,5013,690315776314164000,0,(-2079921434034576132000),1333848569130000,0,0,49166,49166⟩,
  ⟨0,5,6,3113,3195,3740,3785,439194041055000,(-76770395423260000),525233239934788385000,1333848569130000,179540,176950,179567,177199⟩,
  ⟨0,5,13,3113,3195,5013,5013,261060191292285000,0,(-745491755368666845000),1333848569130000,50372,50372,66421,66421⟩,
  ⟨0,6,7,3740,3785,5013,5013,59015388914174000,0,(-68650814566775980000),1333848569130000,114006,114006,115997,115997⟩,
  ⟨0,6,13,3740,3785,5013,5013,59015388914174000,0,(-68650814566775980000),1333848569130000,114006,114006,115997,115997⟩,
  ⟨0,7,8,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩,
  ⟨0,8,9,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩,
  ⟨0,11,12,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block0_pass : block0.all rawOK = true := by decide +kernel

def block1 : List RawArc := [
  ⟨0,12,13,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩,
  ⟨1,2,4,3013,3034,3013,3108,(-42238538022450000),(-50138665688034000),565444753133489922000,1333848569130000,215375,211680,214586,211015⟩,
  ⟨1,2,5,3013,3034,3113,3195,(-35124678987090000),(-54606459104505000),557757470886003465000,1333848569130000,211477,208014,210818,207462⟩,
  ⟨1,2,11,3013,3034,5013,5013,1498864692110940000,0,(-4516079317330262220000),1333848569130000,0,0,23598,23598⟩,
  ⟨1,3,4,3013,3107,3013,3108,(-44045382538080000),(-44143367382576000),552255388525719648000,1333848569130000,215375,211680,211721,208576⟩,
  ⟨1,4,9,3013,3108,5013,5013,690315776314164000,0,(-2079921434034576132000),1333848569130000,0,0,49166,49166⟩,
  ⟨1,5,12,3113,3195,5013,5013,261060191292285000,0,(-745491755368666845000),1333848569130000,50372,50372,66421,66421⟩,
  ⟨1,5,13,3113,3195,5013,5013,261060191292285000,0,(-745491755368666845000),1333848569130000,50372,50372,66421,66421⟩,
  ⟨1,6,7,3740,3785,5013,5013,59015388914174000,0,(-68650814566775980000),1333848569130000,114006,114006,115997,115997⟩,
  ⟨1,6,13,3740,3785,5013,5013,59015388914174000,0,(-68650814566775980000),1333848569130000,114006,114006,115997,115997⟩,
  ⟨1,7,8,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩,
  ⟨1,8,9,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block1_pass : block1.all rawOK = true := by decide +kernel

def block2 : List RawArc := [
  ⟨1,11,12,5013,5013,5013,5013,0,0,170533873411839630000,1333848569130000,127851,127851,127851,127851⟩,
  ⟨2,2,3,3013,3034,3013,3100,(-1392315135750000),(-1622127151260000),18406861451013420000,43316470890000,215375,212004,214586,211329⟩,
  ⟨2,2,4,3013,3034,3013,3100,(-1392315135750000),(-1622127151260000),18406861451013420000,43316470890000,215375,212004,214586,211329⟩,
  ⟨2,3,5,3013,3100,3113,3195,(-1411519482450000),(-1999424906325000),19637555248416105000,43316470890000,211477,208014,208642,205612⟩,
  ⟨2,3,11,3013,3100,5013,5013,23478025112850000,0,(-70739289665017050000),43316470890000,0,0,47155,47155⟩,
  ⟨2,5,6,3113,3195,3740,3785,14262740415000,(-2493103546780000),17056846537635905000,43316470890000,179540,176950,179567,177199⟩,
  ⟨2,5,12,3113,3195,5013,5013,8477878552605000,0,(-24209698662588285000),43316470890000,50372,50372,66421,66421⟩,
  ⟨2,5,13,3113,3195,5013,5013,8477878552605000,0,(-24209698662588285000),43316470890000,50372,50372,66421,66421⟩,
  ⟨2,6,13,3740,3785,5013,5013,1916513189822000,0,(-2229421749648940000),43316470890000,114006,114006,115997,115997⟩,
  ⟨2,11,12,5013,5013,5013,5013,0,0,5538054119757390000,43316470890000,127851,127851,127851,127851⟩,
  ⟨3,4,8,3100,3188,5013,5013,31080588125,0,(-89225410012500),151085000,47155,47155,65258,65258⟩,
  ⟨3,5,12,3113,3195,5013,5013,29570282500,0,(-84441835802500),151085000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block2_pass : block2.all rawOK = true := by decide +kernel

def block3 : List RawArc := [
  ⟨3,8,9,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨3,9,10,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨3,10,11,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨3,11,12,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨4,2,3,2613,3013,3013,3107,(-102281354175),(-173035170000),1788242501089275,4451370000,227088,220912,215375,211721⟩,
  ⟨4,3,5,3013,3107,3113,3195,(-123501840000),(-162583575000),1817512845225000,4451370000,211477,208014,208401,205406⟩,
  ⟨4,3,11,3013,3107,5013,5013,2316606600000,0,(-6979935685800000),4451370000,0,0,48920,48920⟩,
  ⟨4,4,2,2613,3013,3013,3188,(-78154928775),(-179479238400),1734965559448275,4451370000,227088,215342,215375,208319⟩,
  ⟨4,4,8,3013,3188,5013,5013,1659928591200,0,(-5001364845285600),4451370000,0,0,65258,65258⟩,
  ⟨4,8,9,5013,5013,5013,5013,0,0,569112105870000,4451370000,127851,127851,127851,127851⟩,
  ⟨4,9,10,5013,5013,5013,5013,0,0,569112105870000,4451370000,127851,127851,127851,127851⟩,
  ⟨4,10,11,5013,5013,5013,5013,0,0,569112105870000,4451370000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block3_pass : block3.all rawOK = true := by decide +kernel

def block4 : List RawArc := [
  ⟨4,11,12,5013,5013,5013,5013,0,0,569112105870000,4451370000,127851,127851,127851,127851⟩,
  ⟨4,12,5,3113,3195,5013,5013,871219965000,0,(-2487883341405000),4451370000,50372,50372,66421,66421⟩,
  ⟨5,2,4,2613,3013,3013,3188,(-71565183135600),(-164346077900400),1588554121405218000,4075466010000,227088,215342,215375,208319⟩,
  ⟨5,4,8,3013,3188,5013,5013,1519752919317600,0,(-4579015545903928800),4075466010000,0,0,65258,65258⟩,
  ⟨5,5,12,3113,3195,5013,5013,797648219445000,0,(-2277789533276565000),4075466010000,50372,50372,66421,66421⟩,
  ⟨5,8,9,5013,5013,5013,5013,0,0,521052404844510000,4075466010000,127851,127851,127851,127851⟩,
  ⟨5,9,10,5013,5013,5013,5013,0,0,521052404844510000,4075466010000,127851,127851,127851,127851⟩,
  ⟨5,10,11,5013,5013,5013,5013,0,0,521052404844510000,4075466010000,127851,127851,127851,127851⟩,
  ⟨5,11,12,5013,5013,5013,5013,0,0,521052404844510000,4075466010000,127851,127851,127851,127851⟩,
  ⟨6,2,3,2613,3013,2871,3013,(-196890724800),(-231992145000),2740493890457400,6724410000,235845,227088,220275,215375⟩,
  ⟨6,2,4,2613,3013,3013,3188,(-118080639600),(-271166636400),2621071846338000,6724410000,227088,215342,215375,208319⟩,
  ⟨6,3,5,2871,3013,3113,3195,(-154519365000),(-283901310000),2771402953935000,6724410000,215473,211277,211477,208014⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block4_pass : block4.all rawOK = true := by decide +kernel

def block5 : List RawArc := [
  ⟨6,4,8,3013,3188,5013,5013,2507551701600,0,(-7555253276920800),6724410000,0,0,65258,65258⟩,
  ⟨6,5,12,3113,3195,5013,5013,1316098245000,0,(-3758291856165000),6724410000,50372,50372,66421,66421⟩,
  ⟨6,8,9,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨6,9,10,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨6,10,11,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨6,11,12,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨7,2,4,2613,3013,3013,3188,(-5081128002627600),(-11668571530928400),112787342619770478000,289358086710000,227088,215342,215375,208319⟩,
  ⟨7,3,5,2871,3013,3113,3195,(-6649122795315000),(-12216557270610000),119256240510776985000,289358086710000,215473,211277,211477,208014⟩,
  ⟨8,2,3,3013,3034,3013,3100,(-20904679050750000),(-24355152512460000),276366693922193820000,650367792690000,215375,212004,214586,211329⟩,
  ⟨8,2,4,3013,3034,3013,3100,(-20904679050750000),(-24355152512460000),276366693922193820000,650367792690000,215375,212004,214586,211329⟩,
  ⟨8,3,5,3013,3100,3113,3195,(-17963606963610000),(-24031883071350000),266191820222937840000,650367792690000,211477,208014,208642,205612⟩,
  ⟨8,3,11,3013,3100,5013,5013,352506819129850000,0,(-1062103046038238050000),650367792690000,0,0,47155,47155⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block5_pass : block5.all rawOK = true := by decide +kernel

def block6 : List RawArc := [
  ⟨8,5,12,3113,3195,5013,5013,127289667132705000,0,(-363492407330729985000),650367792690000,50372,50372,66421,66421⟩,
  ⟨8,11,12,5013,5013,5013,5013,0,0,83150172663209190000,650367792690000,127851,127851,127851,127851⟩,
  ⟨9,4,8,3100,3188,5013,5013,31080588125,0,(-89225410012500),151085000,47155,47155,65258,65258⟩,
  ⟨9,5,12,3113,3195,5013,5013,29570282500,0,(-84441835802500),151085000,50372,50372,66421,66421⟩,
  ⟨9,8,9,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨9,9,10,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨9,10,11,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨9,11,12,5013,5013,5013,5013,0,0,19316368335000,151085000,127851,127851,127851,127851⟩,
  ⟨10,2,4,3013,3034,3013,3188,(-28063980120000),(-40994421441600),434089904633140800,1050523320000,215375,208319,214586,207757⟩,
  ⟨10,2,9,3013,3034,5013,5013,1180488062160000,0,(-3556810531288080000),1050523320000,0,0,23598,23598⟩,
  ⟨10,3,11,3013,3107,5013,5013,546719157600000,0,(-1647264821848800000),1050523320000,0,0,48920,48920⟩,
  ⟨10,4,8,3013,3188,5013,5013,391743147523200,0,(-1180322103487401600),1050523320000,0,0,65258,65258⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block6_pass : block6.all rawOK = true := by decide +kernel

def block7 : List RawArc := [
  ⟨10,5,12,3113,3195,5013,5013,205607911740000,0,(-587140468571580000),1050523320000,50372,50372,66421,66421⟩,
  ⟨10,8,9,5013,5013,5013,5013,0,0,134310456985320000,1050523320000,127851,127851,127851,127851⟩,
  ⟨10,11,12,5013,5013,5013,5013,0,0,134310456985320000,1050523320000,127851,127851,127851,127851⟩,
  ⟨11,2,3,2613,3013,3013,3107,(-111727700875),(-209259592500),1940374495563875,4518815000,227088,220912,215375,211721⟩,
  ⟨11,2,4,2613,3013,3013,3188,(-79350391400),(-182224442600),1761364755467000,4518815000,227088,215342,215375,208319⟩,
  ⟨11,3,5,3013,3107,3113,3195,(-147822937500),(-190782165000),1994916311272500,4518815000,211477,208014,208401,205406⟩,
  ⟨11,3,11,3013,3107,5013,5013,2351706700000,0,(-7085692287100000),4518815000,0,0,48920,48920⟩,
  ⟨11,4,8,3013,3188,5013,5013,1685079024400,0,(-5077143100517200),4518815000,0,0,65258,65258⟩,
  ⟨11,5,12,3113,3195,5013,5013,884420267500,0,(-2525578543547500),4518815000,50372,50372,66421,66421⟩,
  ⟨11,8,9,5013,5013,5013,5013,0,0,577735016565000,4518815000,127851,127851,127851,127851⟩,
  ⟨11,9,10,5013,5013,5013,5013,0,0,577735016565000,4518815000,127851,127851,127851,127851⟩,
  ⟨11,10,11,5013,5013,5013,5013,0,0,577735016565000,4518815000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block7_pass : block7.all rawOK = true := by decide +kernel

def block8 : List RawArc := [
  ⟨11,11,12,5013,5013,5013,5013,0,0,577735016565000,4518815000,127851,127851,127851,127851⟩,
  ⟨12,2,3,2613,3013,2871,3013,(-196890724800),(-231992145000),2740493890457400,6724410000,235845,227088,220275,215375⟩,
  ⟨12,2,4,2613,3013,3013,3188,(-118080639600),(-271166636400),2621071846338000,6724410000,227088,215342,215375,208319⟩,
  ⟨12,3,5,2871,3013,3113,3195,(-154519365000),(-283901310000),2771402953935000,6724410000,215473,211277,211477,208014⟩,
  ⟨12,4,8,3013,3188,5013,5013,2507551701600,0,(-7555253276920800),6724410000,0,0,65258,65258⟩,
  ⟨12,5,12,3113,3195,5013,5013,1316098245000,0,(-3758291856165000),6724410000,50372,50372,66421,66421⟩,
  ⟨12,8,9,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨12,9,10,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨12,10,11,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨12,11,12,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨13,2,4,2613,3013,3013,3188,(-5081128002627600),(-11668571530928400),112787342619770478000,289358086710000,227088,215342,215375,208319⟩,
  ⟨13,3,5,2871,3013,3113,3195,(-6649122795315000),(-12216557270610000),119256240510776985000,289358086710000,215473,211277,211477,208014⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block8_pass : block8.all rawOK = true := by decide +kernel

def block9 : List RawArc := [
  ⟨14,4,8,3107,3188,5013,5013,112201215000,0,(-321396568905000),556267500,48920,48920,65258,65258⟩,
  ⟨14,5,12,3113,3195,5013,5013,108872403750,0,(-310899486363750),556267500,50372,50372,66421,66421⟩,
  ⟨14,8,9,5013,5013,5013,5013,0,0,71119356142500,556267500,127851,127851,127851,127851⟩,
  ⟨14,9,10,5013,5013,5013,5013,0,0,71119356142500,556267500,127851,127851,127851,127851⟩,
  ⟨14,10,11,5013,5013,5013,5013,0,0,71119356142500,556267500,127851,127851,127851,127851⟩,
  ⟨14,11,12,5013,5013,5013,5013,0,0,71119356142500,556267500,127851,127851,127851,127851⟩,
  ⟨15,2,3,2613,3013,3013,3100,(-1015662951193275),(-1678886664840000),17447962911042007575,43316470890000,227088,221383,215375,212004⟩,
  ⟨15,2,5,2613,3013,3113,3195,(-750132984637575),(-1877399238330000),17264931826038833475,43316470890000,220507,214850,211477,208014⟩,
  ⟨15,3,4,3013,3100,3013,3100,(-1674903541080000),(-1674903541080000),19421950441185600000,43316470890000,215375,212004,212004,209100⟩,
  ⟨15,3,9,3013,3100,5013,5013,23478025112850000,0,(-70739289665017050000),43316470890000,0,0,47155,47155⟩,
  ⟨15,5,6,3113,3195,3740,3785,14262740415000,(-2493103546780000),17056846537635905000,43316470890000,179540,176950,179567,177199⟩,
  ⟨15,5,13,3113,3195,5013,5013,8477878552605000,0,(-24209698662588285000),43316470890000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block9_pass : block9.all rawOK = true := by decide +kernel

def block10 : List RawArc := [
  ⟨15,6,7,3740,3785,5013,5013,1916513189822000,0,(-2229421749648940000),43316470890000,114006,114006,115997,115997⟩,
  ⟨15,6,13,3740,3785,5013,5013,1916513189822000,0,(-2229421749648940000),43316470890000,114006,114006,115997,115997⟩,
  ⟨15,7,8,5013,5013,5013,5013,0,0,5538054119757390000,43316470890000,127851,127851,127851,127851⟩,
  ⟨15,8,9,5013,5013,5013,5013,0,0,5538054119757390000,43316470890000,127851,127851,127851,127851⟩,
  ⟨16,2,5,2613,3013,3113,3195,(-2564402461500),(-6336083160000),59187981439339500,150074760000,220507,214850,211477,208014⟩,
  ⟨16,3,9,3013,3107,5013,5013,78102736800000,0,(-235323545978400000),150074760000,0,0,48920,48920⟩,
  ⟨16,4,8,3100,3188,5013,5013,30872765685000,0,(-88628798315700000),150074760000,47155,47155,65258,65258⟩,
  ⟨16,8,9,5013,5013,5013,5013,0,0,19187208140760000,150074760000,127851,127851,127851,127851⟩,
  ⟨17,2,3,2613,3013,2871,3013,(-196890724800),(-231992145000),2740493890457400,6724410000,235845,227088,220275,215375⟩,
  ⟨17,2,5,2613,3013,3113,3195,(-114903355875),(-283901310000),2652039918441375,6724410000,220507,214850,211477,208014⟩,
  ⟨17,3,4,2871,3013,3013,3188,(-157502730000),(-271166636400),2739850604713200,6724410000,220275,211645,215375,208319⟩,
  ⟨17,4,8,3013,3188,5013,5013,2507551701600,0,(-7555253276920800),6724410000,0,0,65258,65258⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block10_pass : block10.all rawOK = true := by decide +kernel

def block11 : List RawArc := [
  ⟨17,5,12,3113,3195,5013,5013,1316098245000,0,(-3758291856165000),6724410000,50372,50372,66421,66421⟩,
  ⟨17,8,9,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨17,9,10,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨17,10,11,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨17,11,12,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨18,2,5,2613,3013,3113,3195,(-4944406306657125),(-12216557270610000),114119929730450807625,289358086710000,220507,214850,211477,208014⟩,
  ⟨18,3,4,2871,3013,3013,3188,(-6777499974630000),(-11668571530928400),117898511371413709200,289358086710000,220275,211645,215375,208319⟩,
  ⟨19,4,8,3110,3188,5013,5013,53583668750,0,(-153346522690000),267832500,49653,49653,65258,65258⟩,
  ⟨19,5,12,3113,3195,5013,5013,52420046250,0,(-149692345286250),267832500,50372,50372,66421,66421⟩,
  ⟨19,8,9,5013,5013,5013,5013,0,0,34242652957500,267832500,127851,127851,127851,127851⟩,
  ⟨19,9,10,5013,5013,5013,5013,0,0,34242652957500,267832500,127851,127851,127851,127851⟩,
  ⟨19,10,11,5013,5013,5013,5013,0,0,34242652957500,267832500,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block11_pass : block11.all rawOK = true := by decide +kernel

def block12 : List RawArc := [
  ⟨19,11,12,5013,5013,5013,5013,0,0,34242652957500,267832500,127851,127851,127851,127851⟩,
  ⟨20,2,3,3013,3034,3013,3107,(-118408985640000),(-122542427700000),1404755988528420000,3151569960000,215375,211721,214586,211055⟩,
  ⟨20,2,5,3013,3034,3113,3195,(-268483745640000),(-155772110340000),1960344665532660000,3151569960000,211477,208014,210818,207462⟩,
  ⟨20,2,11,3013,3034,5013,5013,3541464186480000,0,(-10670431593864240000),3151569960000,0,0,23598,23598⟩,
  ⟨20,3,9,3013,3107,5013,5013,1640157472800000,0,(-4941794465546400000),3151569960000,0,0,48920,48920⟩,
  ⟨20,5,6,3113,3195,3740,3785,1037712060000,(-181390359920000),1241002419076420000,3151569960000,179540,176950,179567,177199⟩,
  ⟨20,5,12,3113,3195,5013,5013,616823735220000,0,(-1761421405714740000),3151569960000,50372,50372,66421,66421⟩,
  ⟨20,6,7,3740,3785,5013,5013,139439462008000,0,(-162205703050160000),3151569960000,114006,114006,115997,115997⟩,
  ⟨20,7,8,5013,5013,5013,5013,0,0,402931370955960000,3151569960000,127851,127851,127851,127851⟩,
  ⟨20,8,9,5013,5013,5013,5013,0,0,402931370955960000,3151569960000,127851,127851,127851,127851⟩,
  ⟨20,11,12,5013,5013,5013,5013,0,0,402931370955960000,3151569960000,127851,127851,127851,127851⟩,
  ⟨21,2,3,2613,3013,3013,3100,(-56036945775),(-92628840000),962652571290075,2389890000,227088,221383,215375,212004⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block12_pass : block12.all rawOK = true := by decide +kernel

def block13 : List RawArc := [
  ⟨21,2,5,2613,3013,3113,3195,(-40837245375),(-100899990000),942548666824875,2389890000,220507,214850,211477,208014⟩,
  ⟨21,3,4,3013,3100,3013,3100,(-79772880000),(-79772880000),994317855000000,2389890000,215375,212004,212004,209100⟩,
  ⟨21,3,9,3013,3100,5013,5013,1295347850000,0,(-3902883072050000),2389890000,0,0,47155,47155⟩,
  ⟨21,4,8,3013,3100,5013,5013,1295347850000,0,(-3902883072050000),2389890000,0,0,47155,47155⟩,
  ⟨21,8,9,5013,5013,5013,5013,0,0,305549826390000,2389890000,127851,127851,127851,127851⟩,
  ⟨22,2,3,2613,3013,2871,3013,(-196890724800),(-231992145000),2740493890457400,6724410000,235845,227088,220275,215375⟩,
  ⟨22,2,5,2613,3013,3113,3195,(-114903355875),(-283901310000),2652039918441375,6724410000,220507,214850,211477,208014⟩,
  ⟨22,3,4,2871,3013,3013,3188,(-157502730000),(-271166636400),2739850604713200,6724410000,220275,211645,215375,208319⟩,
  ⟨22,4,8,3013,3188,5013,5013,2507551701600,0,(-7555253276920800),6724410000,0,0,65258,65258⟩,
  ⟨22,5,12,3113,3195,5013,5013,1316098245000,0,(-3758291856165000),6724410000,50372,50372,66421,66421⟩,
  ⟨22,8,9,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨22,9,10,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block13_pass : block13.all rawOK = true := by decide +kernel

def block14 : List RawArc := [
  ⟨22,10,11,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨22,11,12,5013,5013,5013,5013,0,0,859722542910000,6724410000,127851,127851,127851,127851⟩,
  ⟨23,2,5,2613,3013,3113,3195,(-4944406306657125),(-12216557270610000),114119929730450807625,289358086710000,220507,214850,211477,208014⟩,
  ⟨23,3,4,2871,3013,3013,3188,(-6777499974630000),(-11668571530928400),117898511371413709200,289358086710000,220275,211645,215375,208319⟩,
  ⟨24,2,5,3013,3034,3113,3195,(-1848667315110000),(-2874024163395000),29355656362421235000,70202556270000,211477,208014,210818,207462⟩,
  ⟨24,2,11,3013,3034,5013,5013,78887615374260000,0,(-237688385122645380000),70202556270000,0,0,23598,23598⟩,
  ⟨24,3,2,3013,3034,3013,3107,(-2226423927420000),(-2637823710060000),29767218773957280000,70202556270000,215375,211721,214586,211055⟩,
  ⟨24,4,3,3013,3107,3013,3107,(-2322659042550000),12083054871195000,(-15680524373559045000),70202556270000,215375,211721,211721,208611⟩,
  ⟨24,5,6,3113,3195,3740,3785,213176055015000,(-3694214516608000),25741327218076085000,70202556270000,179540,176950,179567,177199⟩,
  ⟨24,5,13,3113,3195,5013,5013,13740010068015000,0,(-39236408177298255000),70202556270000,50372,50372,66421,66421⟩,
  ⟨24,6,7,3740,3785,5013,5013,3106073100746000,0,(-3613200766672420000),70202556270000,114006,114006,115997,115997⟩,
  ⟨24,7,8,5013,5013,5013,5013,0,0,8975467021675770000,70202556270000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block14_pass : block14.all rawOK = true := by decide +kernel

def block15 : List RawArc := [
  ⟨24,8,9,5013,5013,5013,5013,0,0,8975467021675770000,70202556270000,127851,127851,127851,127851⟩,
  ⟨24,9,3,3013,3107,5013,5013,36535202688600000,0,(-110080565700751800000),70202556270000,0,0,48920,48920⟩,
  ⟨24,11,12,5013,5013,5013,5013,0,0,8975467021675770000,70202556270000,127851,127851,127851,127851⟩,
  ⟨24,12,13,5013,5013,5013,5013,0,0,8975467021675770000,70202556270000,127851,127851,127851,127851⟩,
  ⟨24,13,6,3740,3785,5013,5013,3106073100746000,0,(-3613200766672420000),70202556270000,114006,114006,115997,115997⟩,
  ⟨25,2,5,3013,3034,3113,3195,(-3783240560000),(-5890501540000),60158018254400000,143927630000,211477,208014,210818,207462⟩,
  ⟨25,2,11,3013,3034,5013,5013,161733533940000,0,(-487303137761220000),143927630000,0,0,23598,23598⟩,
  ⟨25,3,2,3013,3034,3013,3107,(-4564561980000),(-5406472995000),61023438592435000,143927630000,215375,211721,214586,211055⟩,
  ⟨25,4,3,3013,3107,3013,3110,(-4735831485000),(-4770384850000),59559899728175000,143927630000,215375,211599,211721,208506⟩,
  ⟨25,4,8,3013,3110,5013,5013,73674624870000,0,(-221981644733310000),143927630000,0,0,49653,49653⟩,
  ⟨25,8,9,5013,5013,5013,5013,0,0,18401291423130000,143927630000,127851,127851,127851,127851⟩,
  ⟨25,9,3,3013,3107,5013,5013,74903613400000,0,(-225684587174200000),143927630000,0,0,48920,48920⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block15_pass : block15.all rawOK = true := by decide +kernel

def block16 : List RawArc := [
  ⟨25,11,12,5013,5013,5013,5013,0,0,18401291423130000,143927630000,127851,127851,127851,127851⟩,
  ⟨25,12,5,3113,3195,5013,5013,28169445535000,0,(-80441561372095000),143927630000,50372,50372,66421,66421⟩,
  ⟨26,2,5,3013,3034,3113,3195,(-56113023985920000),(-87367918841280000),892263726749260800000,2134734608160000,211477,208014,210818,207462⟩,
  ⟨26,2,11,3013,3034,5013,5013,2398831775398080000,0,(-7227680139274415040000),2134734608160000,0,0,23598,23598⟩,
  ⟨26,3,2,3013,3034,3013,3107,(-67701583287360000),(-80188807461840000),905099641202995920000,2134734608160000,215375,211721,214586,211055⟩,
  ⟨26,4,3,3013,3107,3013,3110,(-70241852585520000),(-70754348095200000),883392432768291600000,2134734608160000,215375,211599,211721,208506⟩,
  ⟨26,5,13,3113,3195,5013,5013,417809216175120000,0,(-1193109238270913040000),2134734608160000,50372,50372,66421,66421⟩,
  ⟨26,6,7,3740,3785,5013,5013,94450146774368000,0,(-109870995198247360000),2134734608160000,114006,114006,115997,115997⟩,
  ⟨26,7,8,5013,5013,5013,5013,0,0,272927954387864160000,2134734608160000,127851,127851,127851,127851⟩,
  ⟨26,8,9,5013,5013,5013,5013,0,0,272927954387864160000,2134734608160000,127851,127851,127851,127851⟩,
  ⟨26,9,3,3013,3107,5013,5013,1110970393948800000,0,(-3347353796967734400000),2134734608160000,0,0,48920,48920⟩,
  ⟨26,11,12,5013,5013,5013,5013,0,0,272927954387864160000,2134734608160000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block16_pass : block16.all rawOK = true := by decide +kernel

def block17 : List RawArc := [
  ⟨26,12,5,3113,3195,5013,5013,417809216175120000,0,(-1193109238270913040000),2134734608160000,50372,50372,66421,66421⟩,
  ⟨26,13,6,3740,3785,5013,5013,94450146774368000,0,(-109870995198247360000),2134734608160000,114006,114006,115997,115997⟩,
  ⟨27,2,5,2613,3013,3113,3195,(-242676504125),(-599601090000),5601122537338625,14201990000,220507,214850,211477,208014⟩,
  ⟨27,3,2,2613,3013,3013,3107,(-326361730200),(-552215675000),5705907318117600,14201990000,227088,220912,215375,211721⟩,
  ⟨27,4,3,3013,3107,3100,3188,(-475917750000),(-594708331250),6288414695585000,14201990000,212004,208319,208854,205671⟩,
  ⟨27,4,8,3100,3188,5013,5013,2921575283750,0,(-8387188541175000),14201990000,47155,47155,65258,65258⟩,
  ⟨27,8,9,5013,5013,5013,5013,0,0,1815738623490000,14201990000,127851,127851,127851,127851⟩,
  ⟨27,9,3,3013,3107,5013,5013,7391078200000,0,(-22269318616600000),14201990000,0,0,48920,48920⟩,
  ⟨27,9,10,5013,5013,5013,5013,0,0,1815738623490000,14201990000,127851,127851,127851,127851⟩,
  ⟨27,10,11,5013,5013,5013,5013,0,0,1815738623490000,14201990000,127851,127851,127851,127851⟩,
  ⟨27,11,12,5013,5013,5013,5013,0,0,1815738623490000,14201990000,127851,127851,127851,127851⟩,
  ⟨27,12,5,3113,3195,5013,5013,2779606555000,0,(-7937532565435000),14201990000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block17_pass : block17.all rawOK = true := by decide +kernel

def block18 : List RawArc := [
  ⟨28,4,2,3013,3023,3100,3188,(-1337140990900000),(-2081398712250000),21175696375076100000,50458150600000,212004,208319,211684,208054⟩,
  ⟨28,4,8,3100,3188,5013,5013,10380044321725000,0,(-29798783305804500000),50458150600000,47155,47155,65258,65258⟩,
  ⟨28,8,9,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨28,9,2,3013,3023,5013,5013,82418343190040000,0,(-248326468031590520000),50458150600000,0,0,16334,16334⟩,
  ⟨28,9,10,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨28,10,11,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨28,11,12,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨28,12,5,3113,3195,5013,5013,9875644621700000,0,(-28201203745328900000),50458150600000,50372,50372,66421,66421⟩,
  ⟨29,4,2,3023,3034,3100,3188,(-1628422133000000),(-2081398712250000),22056239267644400000,50458150600000,211684,208054,211329,207757⟩,
  ⟨29,4,8,3100,3188,5013,5013,10380044321725000,0,(-29798783305804500000),50458150600000,47155,47155,65258,65258⟩,
  ⟨29,8,9,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨29,9,2,3023,3034,5013,5013,33320727814400000,0,(-99904376751030800000),50458150600000,16334,16334,23598,23598⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block18_pass : block18.all rawOK = true := by decide +kernel

def block19 : List RawArc := [
  ⟨29,9,10,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨29,10,11,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨29,11,12,5013,5013,5013,5013,0,0,6451125012360600000,50458150600000,127851,127851,127851,127851⟩,
  ⟨29,12,5,3113,3195,5013,5013,9875644621700000,0,(-28201203745328900000),50458150600000,50372,50372,66421,66421⟩,
  ⟨30,2,3,2613,3013,3013,3100,(-2412780265117200),(-3987133041760000),41445324958441003600,102901386720000,227088,221383,215375,212004⟩,
  ⟨30,3,5,3013,3100,3113,3195,(-2841024493120000),18757777707405000,(-29966163920214335000),102901386720000,211477,208014,208642,205612⟩,
  ⟨30,3,11,3013,3100,5013,5013,55773734376800000,0,(-168046261677298400000),102901386720000,0,0,47155,47155⟩,
  ⟨30,4,2,2613,3013,3013,3100,(-2412780265117200),(-3987133041760000),41445324958441003600,102901386720000,227088,221383,215375,212004⟩,
  ⟨30,11,12,5013,5013,5013,5013,0,0,13156045193538720000,102901386720000,127851,127851,127851,127851⟩,
  ⟨30,12,5,3113,3195,5013,5013,20139809213040000,0,(-57511877428333680000),102901386720000,50372,50372,66421,66421⟩,
  ⟨31,4,2,2613,3013,3100,3188,(-62299693011600),(-148586054100000),1400584556208670800,3548323680000,221383,215342,212004,208319⟩,
  ⟨31,4,8,3100,3188,5013,5013,729946631580000,0,(-2095513354767600000),3548323680000,47155,47155,65258,65258⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block19_pass : block19.all rawOK = true := by decide +kernel

def block20 : List RawArc := [
  ⟨31,8,9,5013,5013,5013,5013,0,0,453656730811680000,3548323680000,127851,127851,127851,127851⟩,
  ⟨31,9,10,5013,5013,5013,5013,0,0,453656730811680000,3548323680000,127851,127851,127851,127851⟩,
  ⟨31,10,11,5013,5013,5013,5013,0,0,453656730811680000,3548323680000,127851,127851,127851,127851⟩,
  ⟨31,11,12,5013,5013,5013,5013,0,0,453656730811680000,3548323680000,127851,127851,127851,127851⟩,
  ⟨31,12,5,3113,3195,5013,5013,694476179760000,0,(-1983168187183920000),3548323680000,50372,50372,66421,66421⟩,
  ⟨32,2,3,2613,3013,2871,3013,(-213937899820616400),(-252108397464000000),2977726911420769213200,7305998457120000,235845,227088,220275,215375⟩,
  ⟨32,3,5,2871,3013,3113,3195,(-167883612433680000),(-308544788500080000),3011383886579793120000,7305998457120000,215473,211277,211477,208014⟩,
  ⟨32,4,2,2613,3013,3013,3100,(-171307398823321200),1254532309780640000,(-1824000070762048744400),7305998457120000,227088,221383,215375,212004⟩,
  ⟨33,3,5,2871,3013,3113,3195,(-5789090083920000),(-10639475465520000),103840823675165280000,251930981280000,215473,211277,211477,208014⟩,
  ⟨33,4,2,2613,3013,3100,3188,(-4423278203823600),(-10549609841100000),99441503490815626800,251930981280000,221383,215342,212004,208319⟩,
  ⟨33,4,8,3100,3188,5013,5013,51826210842180000,0,(-148781448188499600000),251930981280000,47155,47155,65258,65258⟩,
  ⟨33,8,9,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block20_pass : block20.all rawOK = true := by decide +kernel

def block21 : List RawArc := [
  ⟨33,9,10,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨33,10,11,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨33,11,12,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨33,12,5,3113,3195,5013,5013,49307808762960000,0,(-140804941290058320000),251930981280000,50372,50372,66421,66421⟩,
  ⟨34,4,2,3013,3034,3100,3188,(-13279533181200000),(-20141627769900000),207592779332554200000,496210314600000,212004,208319,211329,207757⟩,
  ⟨34,4,8,3100,3188,5013,5013,102078355968225000,0,(-293044106116534500000),496210314600000,47155,47155,65258,65258⟩,
  ⟨34,8,9,5013,5013,5013,5013,0,0,63440984931924600000,496210314600000,127851,127851,127851,127851⟩,
  ⟨34,9,2,3013,3034,5013,5013,557598619234800000,0,(-1680044639754452400000),496210314600000,0,0,23598,23598⟩,
  ⟨34,9,10,5013,5013,5013,5013,0,0,63440984931924600000,496210314600000,127851,127851,127851,127851⟩,
  ⟨34,10,11,5013,5013,5013,5013,0,0,63440984931924600000,496210314600000,127851,127851,127851,127851⟩,
  ⟨34,11,12,5013,5013,5013,5013,0,0,63440984931924600000,496210314600000,127851,127851,127851,127851⟩,
  ⟨34,12,5,3113,3195,5013,5013,97118040719700000,0,(-277333354793394900000),496210314600000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block21_pass : block21.all rawOK = true := by decide +kernel

def block22 : List RawArc := [
  ⟨35,4,2,3013,3034,3100,3188,(-13599807764400000),(-20627401731300000),212599483255715400000,508177870200000,212004,208319,211329,207757⟩,
  ⟨35,4,8,3100,3188,5013,5013,104540272548075000,0,(-300111717429751500000),508177870200000,47155,47155,65258,65258⟩,
  ⟨35,5,6,3113,3195,3740,3785,1543125483900000,(-26741448814080000),186334708261802100000,508177870200000,179540,176950,179567,177199⟩,
  ⟨35,6,7,3740,3785,5013,5013,22484047545960000,0,(-26155011551869200000),508177870200000,114006,114006,115997,115997⟩,
  ⟨35,7,4,3100,3188,5013,5013,104540272548075000,0,(-300111717429751500000),508177870200000,47155,47155,65258,65258⟩,
  ⟨35,8,9,5013,5013,5013,5013,0,0,64971048882940200000,508177870200000,127851,127851,127851,127851⟩,
  ⟨35,9,2,3013,3034,5013,5013,571046732427600000,0,(-1720563804804358800000),508177870200000,0,0,23598,23598⟩,
  ⟨35,9,10,5013,5013,5013,5013,0,0,64971048882940200000,508177870200000,127851,127851,127851,127851⟩,
  ⟨35,10,11,5013,5013,5013,5013,0,0,64971048882940200000,508177870200000,127851,127851,127851,127851⟩,
  ⟨35,11,12,5013,5013,5013,5013,0,0,64971048882940200000,508177870200000,127851,127851,127851,127851⟩,
  ⟨35,12,5,3113,3195,5013,5013,99460324863900000,0,(-284022055623606300000),508177870200000,50372,50372,66421,66421⟩,
  ⟨36,4,2,2613,3013,3013,3188,(-1964343634500),(-4511025792000),43606572307044500,111880600000,227088,215342,215375,208319⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block22_pass : block22.all rawOK = true := by decide +kernel

def block23 : List RawArc := [
  ⟨37,2,3,2613,3013,3013,3100,(-482534140068525),(-797390397070000),8288688583794625825,20579342790000,227088,221383,215375,212004⟩,
  ⟨37,3,5,3013,3100,3113,3195,(-568179096340000),(-760431812850000),8422294670447230000,20579342790000,211477,208014,208642,205612⟩,
  ⟨37,3,11,3013,3100,5013,5013,11154240336350000,0,(-33607726133422550000),20579342790000,0,0,47155,47155⟩,
  ⟨37,4,2,2613,3013,3013,3100,(-482534140068525),(-797390397070000),8288688583794625825,20579342790000,227088,221383,215375,212004⟩,
  ⟨37,11,12,5013,5013,5013,5013,0,0,2631089555044290000,20579342790000,127851,127851,127851,127851⟩,
  ⟨37,12,5,3113,3195,5013,5013,4027778932155000,0,(-11501853160780635000),20579342790000,50372,50372,66421,66421⟩,
  ⟨38,4,2,2613,3013,3100,3188,(-1324846640463225),(-3159786590881250),29784412318568491925,75457590230000,221383,215342,212004,208319⟩,
  ⟨38,4,8,3100,3188,5013,5013,15522826771973750,0,(-44562560325822975000),75457590230000,47155,47155,65258,65258⟩,
  ⟨38,8,9,5013,5013,5013,5013,0,0,9647328368495730000,75457590230000,127851,127851,127851,127851⟩,
  ⟨38,9,10,5013,5013,5013,5013,0,0,9647328368495730000,75457590230000,127851,127851,127851,127851⟩,
  ⟨38,10,11,5013,5013,5013,5013,0,0,9647328368495730000,75457590230000,127851,127851,127851,127851⟩,
  ⟨38,11,12,5013,5013,5013,5013,0,0,9647328368495730000,75457590230000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block23_pass : block23.all rawOK = true := by decide +kernel

def block24 : List RawArc := [
  ⟨38,12,5,3113,3195,5013,5013,14768522751235000,0,(-42173461589528995000),75457590230000,50372,50372,66421,66421⟩,
  ⟨39,2,3,2613,3013,2871,3013,(-213937899820616400),(-252108397464000000),2977726911420769213200,7305998457120000,235845,227088,220275,215375⟩,
  ⟨39,3,5,2871,3013,3113,3195,(-167883612433680000),(-308544788500080000),3011383886579793120000,7305998457120000,215473,211277,211477,208014⟩,
  ⟨39,4,2,2613,3013,3013,3100,(-171307398823321200),1254532309780640000,(-1824000070762048744400),7305998457120000,227088,221383,215375,212004⟩,
  ⟨40,3,5,2871,3013,3113,3195,(-5789090083920000),(-10639475465520000),103840823675165280000,251930981280000,215473,211277,211477,208014⟩,
  ⟨40,4,2,2613,3013,3100,3188,(-4423278203823600),(-10549609841100000),99441503490815626800,251930981280000,221383,215342,212004,208319⟩,
  ⟨40,4,8,3100,3188,5013,5013,51826210842180000,0,(-148781448188499600000),251930981280000,47155,47155,65258,65258⟩,
  ⟨40,8,9,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨40,9,10,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨40,10,11,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨40,11,12,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨40,12,5,3113,3195,5013,5013,49307808762960000,0,(-140804941290058320000),251930981280000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block24_pass : block24.all rawOK = true := by decide +kernel

def block25 : List RawArc := [
  ⟨41,2,5,3013,3023,3113,3195,(-9697597834860000),(-15460332591600000),155903364984011580000,371555472600000,211477,208014,211165,207753⟩,
  ⟨41,2,11,3013,3023,5013,5013,606898708944840000,0,(-1828585810050802920000),371555472600000,0,0,16334,16334⟩,
  ⟨41,4,8,3107,3188,5013,5013,74944114954800000,0,(-214674871444971600000),371555472600000,48920,48920,65258,65258⟩,
  ⟨41,5,6,3113,3195,3740,3785,1128259910700000,(-19552074647040000),136239070313607300000,371555472600000,179540,176950,179567,177199⟩,
  ⟨41,5,13,3113,3195,5013,5013,72720655850700000,0,(-207663409397421900000),371555472600000,50372,50372,66421,66421⟩,
  ⟨41,8,9,5013,5013,5013,5013,0,0,47503738727382600000,371555472600000,127851,127851,127851,127851⟩,
  ⟨41,9,10,5013,5013,5013,5013,0,0,47503738727382600000,371555472600000,127851,127851,127851,127851⟩,
  ⟨41,10,11,5013,5013,5013,5013,0,0,47503738727382600000,371555472600000,127851,127851,127851,127851⟩,
  ⟨41,11,12,5013,5013,5013,5013,0,0,47503738727382600000,371555472600000,127851,127851,127851,127851⟩,
  ⟨41,12,5,3113,3195,5013,5013,72720655850700000,0,(-207663409397421900000),371555472600000,50372,50372,66421,66421⟩,
  ⟨41,13,6,3740,3785,5013,5013,16439265465480000,0,(-19123299631659600000),371555472600000,114006,114006,115997,115997⟩,
  ⟨42,2,11,3023,3034,5013,5013,2698978952966400000,0,(-8092254516833494800000),4087110198600000,16334,16334,23598,23598⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block25_pass : block25.all rawOK = true := by decide +kernel

def block26 : List RawArc := [
  ⟨42,4,8,3107,3188,5013,5013,824385264502800000,0,(-2361423585894687600000),4087110198600000,48920,48920,65258,65258⟩,
  ⟨42,8,9,5013,5013,5013,5013,0,0,522541126001208600000,4087110198600000,127851,127851,127851,127851⟩,
  ⟨42,9,10,5013,5013,5013,5013,0,0,522541126001208600000,4087110198600000,127851,127851,127851,127851⟩,
  ⟨42,10,11,5013,5013,5013,5013,0,0,522541126001208600000,4087110198600000,127851,127851,127851,127851⟩,
  ⟨42,11,12,5013,5013,5013,5013,0,0,522541126001208600000,4087110198600000,127851,127851,127851,127851⟩,
  ⟨42,12,5,3113,3195,5013,5013,799927214357700000,0,(-2284297503371640900000),4087110198600000,50372,50372,66421,66421⟩,
  ⟨43,2,5,2613,3013,3113,3195,(-3622567300),(-8951855000),83608699579900,211970000,220507,214850,211477,208014⟩,
  ⟨43,3,2,2613,3013,3013,3107,(-4870540675),(-8239770000),85154404813775,211970000,227088,220912,215375,211721⟩,
  ⟨43,4,3,3013,3107,3100,3144,(-6534990000),(-7500847500),87827623560000,211970000,212004,210195,208854,207297⟩,
  ⟨43,4,8,3100,3144,5013,5013,48189452500,0,(-139391857400000),211970000,47155,47155,57158,57158⟩,
  ⟨43,8,9,5013,5013,5013,5013,0,0,27100576470000,211970000,127851,127851,127851,127851⟩,
  ⟨43,9,10,5013,5013,5013,5013,0,0,27100576470000,211970000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block26_pass : block26.all rawOK = true := by decide +kernel

def block27 : List RawArc := [
  ⟨43,10,11,5013,5013,5013,5013,0,0,27100576470000,211970000,127851,127851,127851,127851⟩,
  ⟨43,11,12,5013,5013,5013,5013,0,0,27100576470000,211970000,127851,127851,127851,127851⟩,
  ⟨43,12,5,3113,3195,5013,5013,41486665000,0,(-118470635305000),211970000,50372,50372,66421,66421⟩,
  ⟨44,2,5,2613,3013,3113,3195,(-161189754580800),(-398321740080000),3720252696507230400,9431817120000,220507,214850,211477,208014⟩,
  ⟨44,3,2,2613,3013,3013,3107,(-216719577874800),(-366636805920000),3789030396593732400,9431817120000,227088,220912,215375,211721⟩,
  ⟨44,4,3,3013,3107,3100,3144,(-290780915040000),(-333757710360000),3907977937925760000,9431817120000,212004,210195,208854,207297⟩,
  ⟨44,4,8,3100,3144,5013,5013,2144237878440000,0,(-6202380086870400000),9431817120000,47155,47155,57158,57158⟩,
  ⟨44,5,6,3113,3195,3740,3785,28640517840000,(-496323176448000),3458385330203760000,9431817120000,179540,176950,179567,177199⟩,
  ⟨44,5,13,3113,3195,5013,5013,1845990645840000,0,(-5271469388531280000),9431817120000,50372,50372,66421,66421⟩,
  ⟨44,8,9,5013,5013,5013,5013,0,0,1205867250609120000,9431817120000,127851,127851,127851,127851⟩,
  ⟨44,9,3,3013,3107,5013,5013,4908558441600000,0,(-14789486584540800000),9431817120000,0,0,48920,48920⟩,
  ⟨44,9,10,5013,5013,5013,5013,0,0,1205867250609120000,9431817120000,127851,127851,127851,127851⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block27_pass : block27.all rawOK = true := by decide +kernel

def block28 : List RawArc := [
  ⟨44,10,11,5013,5013,5013,5013,0,0,1205867250609120000,9431817120000,127851,127851,127851,127851⟩,
  ⟨44,11,12,5013,5013,5013,5013,0,0,1205867250609120000,9431817120000,127851,127851,127851,127851⟩,
  ⟨44,12,5,3113,3195,5013,5013,1845990645840000,0,(-5271469388531280000),9431817120000,50372,50372,66421,66421⟩,
  ⟨44,13,6,3740,3785,5013,5013,417305508576000,0,(-485438859491520000),9431817120000,114006,114006,115997,115997⟩,
  ⟨45,4,8,3144,3188,5013,5013,1032750000,0,(-2926309620000),5610000,57158,57158,65258,65258⟩,
  ⟨45,8,9,5013,5013,5013,5013,0,0,717244110000,5610000,127851,127851,127851,127851⟩,
  ⟨45,9,10,5013,5013,5013,5013,0,0,717244110000,5610000,127851,127851,127851,127851⟩,
  ⟨45,10,11,5013,5013,5013,5013,0,0,717244110000,5610000,127851,127851,127851,127851⟩,
  ⟨45,11,12,5013,5013,5013,5013,0,0,717244110000,5610000,127851,127851,127851,127851⟩,
  ⟨45,12,5,3144,3195,5013,5013,1018930000,0,(-2882859540000),5610000,57158,57158,66421,66421⟩,
  ⟨46,2,5,2613,3013,3144,3195,(-1422016516800),(-3558345120000),32961777488798400,83207520000,218397,214850,210195,208014⟩,
  ⟨46,4,8,3144,3188,5013,5013,15317748000000,0,(-43403024283840000),83207520000,57158,57158,65258,65258⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block28_pass : block28.all rawOK = true := by decide +kernel

def block29 : List RawArc := [
  ⟨46,5,6,3144,3195,3740,3785,(-37524960000),(-4630036224000),32377552468800000,83207520000,179590,177086,179567,177199⟩,
  ⟨46,5,13,3144,3195,5013,5013,15112769760000,0,(-42758572697280000),83207520000,57158,57158,66421,66421⟩,
  ⟨46,8,9,5013,5013,5013,5013,0,0,10638164639520000,83207520000,127851,127851,127851,127851⟩,
  ⟨46,9,10,5013,5013,5013,5013,0,0,10638164639520000,83207520000,127851,127851,127851,127851⟩,
  ⟨46,10,11,5013,5013,5013,5013,0,0,10638164639520000,83207520000,127851,127851,127851,127851⟩,
  ⟨46,11,12,5013,5013,5013,5013,0,0,10638164639520000,83207520000,127851,127851,127851,127851⟩,
  ⟨46,12,5,3144,3195,5013,5013,15112769760000,0,(-42758572697280000),83207520000,57158,57158,66421,66421⟩,
  ⟨46,13,6,3740,3785,5013,5013,3681470496000,0,(-4282543129920000),83207520000,114006,114006,115997,115997⟩,
  ⟨47,2,5,2613,3013,3113,3195,(-124859513632180800),(-308544788500080000),2881752276890876030400,7305998457120000,220507,214850,211477,208014⟩,
  ⟨47,3,2,2613,3013,2871,3013,(-213937899820616400),(-252108397464000000),2977726911420769213200,7305998457120000,235845,227088,220275,215375⟩,
  ⟨47,4,3,2871,3013,3013,3100,(-211616701789680000),(-283086445964960000),3064070001886950320000,7305998457120000,220275,216117,215375,212004⟩,
  ⟨48,2,5,2613,3013,3113,3195,(-4305500470075200),(-10639475465520000),99370768168650897600,251930981280000,220507,214850,211477,208014⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block29_pass : block29.all rawOK = true := by decide +kernel

def block30 : List RawArc := [
  ⟨48,4,3,2871,3013,3100,3188,(-5900862279840000),(-10549609841100000),103893464311853040000,251930981280000,216117,211645,212004,208319⟩,
  ⟨48,4,8,3100,3188,5013,5013,51826210842180000,0,(-148781448188499600000),251930981280000,47155,47155,65258,65258⟩,
  ⟨48,8,9,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨48,9,10,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨48,10,11,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨48,11,12,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨48,12,5,3113,3195,5013,5013,49307808762960000,0,(-140804941290058320000),251930981280000,50372,50372,66421,66421⟩,
  ⟨49,2,5,3013,3023,3113,3195,(-2000134718010000),(-3188701830600000),32155152056128530000,76633514100000,211477,208014,211165,207753⟩,
  ⟨49,2,11,3013,3023,5013,5013,125173181930940000,0,(-377146797157922220000),76633514100000,0,0,16334,16334⟩,
  ⟨49,3,2,3013,3023,3013,3107,(-2413955694150000),(-2930824289250000),32604243811939800000,76633514100000,215375,211721,215001,211406⟩,
  ⟨49,4,3,3013,3107,3110,3149,(-2521568713950000),(-3169483544700000),33670155309194250000,76633514100000,211599,209986,208506,207116⟩,
  ⟨49,4,8,3110,3149,5013,5013,16710035997600000,0,(-48163128076928700000),76633514100000,49653,49653,58157,58157⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block30_pass : block30.all rawOK = true := by decide +kernel

def block31 : List RawArc := [
  ⟨49,5,13,3113,3195,5013,5013,14998673997450000,0,(-42830688781816650000),76633514100000,50372,50372,66421,66421⟩,
  ⟨49,6,7,3740,3785,5013,5013,3390607257180000,0,(-3944190733368600000),76633514100000,114006,114006,115997,115997⟩,
  ⟨49,7,8,5013,5013,5013,5013,0,0,9797671411199100000,76633514100000,127851,127851,127851,127851⟩,
  ⟨49,8,9,5013,5013,5013,5013,0,0,9797671411199100000,76633514100000,127851,127851,127851,127851⟩,
  ⟨49,9,3,3013,3107,5013,5013,39882037338000000,0,(-120164578499394000000),76633514100000,0,0,48920,48920⟩,
  ⟨49,9,10,5013,5013,5013,5013,0,0,9797671411199100000,76633514100000,127851,127851,127851,127851⟩,
  ⟨49,10,11,5013,5013,5013,5013,0,0,9797671411199100000,76633514100000,127851,127851,127851,127851⟩,
  ⟨49,11,12,5013,5013,5013,5013,0,0,9797671411199100000,76633514100000,127851,127851,127851,127851⟩,
  ⟨49,12,5,3113,3195,5013,5013,14998673997450000,0,(-42830688781816650000),76633514100000,50372,50372,66421,66421⟩,
  ⟨49,13,6,3740,3785,5013,5013,3390607257180000,0,(-3944190733368600000),76633514100000,114006,114006,115997,115997⟩,
  ⟨50,2,5,3013,3023,3149,3195,(-47745820980000),(-77309575200000),771390956561940000,1829341800000,209986,208014,209697,207753⟩,
  ⟨50,2,11,3013,3023,5013,5013,2988046896120000,0,(-9002985298009560000),1829341800000,0,0,16334,16334⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block31_pass : block31.all rawOK = true := by decide +kernel

def block32 : List RawArc := [
  ⟨50,4,8,3149,3188,5013,5013,333080926200000,0,(-942482805541200000),1829341800000,58157,58157,65258,65258⟩,
  ⟨50,5,13,3149,3195,5013,5013,328645231200000,0,(-928514801986200000),1829341800000,58157,58157,66421,66421⟩,
  ⟨50,6,4,3149,3188,3740,3785,(-750499200000),(-101264231640000),709630359543600000,1829341800000,179594,177103,179578,177192⟩,
  ⟨50,6,7,3740,3785,5013,5013,80938211640000,0,(-94152970282800000),1829341800000,114006,114006,115997,115997⟩,
  ⟨50,7,8,5013,5013,5013,5013,0,0,233883178471800000,1829341800000,127851,127851,127851,127851⟩,
  ⟨50,8,9,5013,5013,5013,5013,0,0,233883178471800000,1829341800000,127851,127851,127851,127851⟩,
  ⟨50,9,10,5013,5013,5013,5013,0,0,233883178471800000,1829341800000,127851,127851,127851,127851⟩,
  ⟨50,10,11,5013,5013,5013,5013,0,0,233883178471800000,1829341800000,127851,127851,127851,127851⟩,
  ⟨50,11,12,5013,5013,5013,5013,0,0,233883178471800000,1829341800000,127851,127851,127851,127851⟩,
  ⟨50,12,5,3149,3195,5013,5013,328645231200000,0,(-928514801986200000),1829341800000,58157,58157,66421,66421⟩,
  ⟨50,13,6,3740,3785,5013,5013,80938211640000,0,(-94152970282800000),1829341800000,114006,114006,115997,115997⟩,
  ⟨51,2,11,3023,3034,5013,5013,2153446214400000,0,(-6456602722330800000),3261000600000,16334,16334,23598,23598⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block32_pass : block32.all rawOK = true := by decide +kernel

def block33 : List RawArc := [
  ⟨51,4,8,3110,3188,5013,5013,652409158500000,0,(-1867074020143200000),3261000600000,49653,49653,65258,65258⟩,
  ⟨51,8,9,5013,5013,5013,5013,0,0,416922187710600000,3261000600000,127851,127851,127851,127851⟩,
  ⟨51,9,10,5013,5013,5013,5013,0,0,416922187710600000,3261000600000,127851,127851,127851,127851⟩,
  ⟨51,10,11,5013,5013,5013,5013,0,0,416922187710600000,3261000600000,127851,127851,127851,127851⟩,
  ⟨51,11,12,5013,5013,5013,5013,0,0,416922187710600000,3261000600000,127851,127851,127851,127851⟩,
  ⟨51,12,5,3113,3195,5013,5013,638241446700000,0,(-1822582501353900000),3261000600000,50372,50372,66421,66421⟩,
  ⟨52,2,5,2613,3013,3113,3195,(-78393617614000),(-193721258900000),1809321368320882000,4587104600000,220507,214850,211477,208014⟩,
  ⟨53,2,5,2613,3013,3113,3195,213937899820616400,1343234545604160000,(-3416479302305448733200),7305998457120000,220507,214850,211477,208014⟩,
  ⟨53,3,2,2613,3013,2871,3013,(-213937899820616400),(-252108397464000000),2977726911420769213200,7305998457120000,235845,227088,220275,215375⟩,
  ⟨53,4,3,2871,3013,3013,3100,(-211616701789680000),(-283086445964960000),3064070001886950320000,7305998457120000,220275,216117,215375,212004⟩,
  ⟨54,2,5,2613,3013,3113,3195,(-4305500470075200),(-10639475465520000),99370768168650897600,251930981280000,220507,214850,211477,208014⟩,
  ⟨54,4,3,2871,3013,3100,3188,176327292170700000,(-10549609841100000),(-445159965047623980000),251930981280000,216117,211645,212004,208319⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block33_pass : block33.all rawOK = true := by decide +kernel

def block34 : List RawArc := [
  ⟨54,4,8,3100,3188,5013,5013,51826210842180000,0,(-148781448188499600000),251930981280000,47155,47155,65258,65258⟩,
  ⟨54,8,9,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨54,9,10,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨54,10,11,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨54,11,12,5013,5013,5013,5013,0,0,32209627887629280000,251930981280000,127851,127851,127851,127851⟩,
  ⟨54,12,5,3113,3195,5013,5013,49307808762960000,0,(-140804941290058320000),251930981280000,50372,50372,66421,66421⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem block34_pass : block34.all rawOK = true := by decide +kernel

def groups : List (List RawArc) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34]

def table : List RawArc := groups.flatten

set_option maxRecDepth 22000 in
set_option maxHeartbeats 1500000 in
private theorem groups_pass : groups.all (fun g=>g.all rawOK)=true := by
  simp only [groups,List.all_cons,List.all_nil,block0_pass,block1_pass,block2_pass,block3_pass,block4_pass,block5_pass,block6_pass,block7_pass,block8_pass,block9_pass,block10_pass,block11_pass,block12_pass,block13_pass,block14_pass,block15_pass,block16_pass,block17_pass,block18_pass,block19_pass,block20_pass,block21_pass,block22_pass,block23_pass,block24_pass,block25_pass,block26_pass,block27_pass,block28_pass,block29_pass,block30_pass,block31_pass,block32_pass,block33_pass,block34_pass,Bool.and_self]


theorem raw_all : table.all rawOK=true := A023393ExactArcEndpoints.valid_flatten groups_pass
theorem count : table.length=414 := by decide +kernel

theorem each_raw_arc {A : RawArc} (M : A∈table)
    (co : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos) {x y : ℝ}
    (hx : x∈Icc (μ A.x0) (μ A.x1)) (hy : y∈Icc (μ A.y0) (μ A.y1)) :
    α A.u A.den*x+α A.v A.den*y+κ A.w A.den≤Real.arccos (max 0 (cap x y)) :=
  raw_arc_real A (List.all_eq_true.mp raw_all A M) co hx hy

end
end A023393RawArcInstantiation
#print axioms A023393RawArcInstantiation.raw_all
#print axioms A023393RawArcInstantiation.count
#print axioms A023393RawArcInstantiation.each_raw_arc
