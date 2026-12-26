import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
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

namespace A023393ClippedCorner
noncomputable section
open Set

def g (k t : ℝ) : ℝ := Real.exp t + k * Real.exp (-t)

theorem neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have he : Real.exp ∘ (fun t : ℝ => -t) = (fun t : ℝ => Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' (x := x))
  rw [he,mul_neg_one] at hh
  exact hh

theorem g_deriv (k x : ℝ) :
    HasDerivAt (g k) (Real.exp x-k*Real.exp (-x)) x := by
  have he : Real.exp + (fun t : ℝ => k*Real.exp (-t)) = g k := rfl
  have hh := (Real.hasDerivAt_exp x).add ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,← sub_eq_add_neg] at hh
  exact hh

theorem g_deriv2 (k x : ℝ) :
    HasDerivAt (fun t => Real.exp t-k*Real.exp (-t)) (g k x) x := by
  have he : Real.exp - (fun t : ℝ => k*Real.exp (-t)) =
      (fun t : ℝ => Real.exp t-k*Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp x).sub ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,sub_neg_eq_add] at hh
  exact hh

theorem g_convex {s : Set ℝ} (k : ℝ) (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, 0 ≤ g k x) : ConvexOn ℝ s (g k) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => Real.exp t-k*Real.exp (-t)) (f'' := g k) hs
    (fun x _ => (g_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (g_deriv k x).hasDerivWithinAt)
    (fun x _ => (g_deriv2 k x).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

theorem g_mul_exp (k t : ℝ) : g k t * Real.exp t = (Real.exp t)^2+k := by
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [g,Real.exp_neg]
  field_simp [ht]

theorem clip_g_convex (k : ℝ) : ConvexOn ℝ univ (fun x => max 0 (g k x)) := by
  by_cases hk : 0 ≤ k
  · have hpos (x : ℝ) : 0 ≤ g k x :=
      add_nonneg (Real.exp_pos x).le (mul_nonneg hk (Real.exp_pos _).le)
    exact (g_convex k convex_univ (fun x _ => hpos x)).congr
      (fun x _ => (max_eq_right (hpos x)).symm)
  · have hk' : 0 < -k := neg_pos.mpr (lt_of_not_ge hk)
    let r := Real.sqrt (-k)
    let e := Real.log r
    have hr : 0 < r := Real.sqrt_pos.2 hk'
    have hr2 : r^2 = -k := Real.sq_sqrt hk'.le
    have he : Real.exp e = r := Real.exp_log hr
    have hl (x : ℝ) (hxe : x ≤ e) : g k x ≤ 0 := by
      have hh : Real.exp x ≤ r := by rw [← he]; exact Real.exp_le_exp.2 hxe
      have h2 := (sq_le_sq₀ (Real.exp_pos x).le hr.le).2 hh
      apply nonpos_of_mul_nonpos_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hu (x : ℝ) (hex : e ≤ x) : 0 ≤ g k x := by
      have hh : r ≤ Real.exp x := by rw [← he]; exact Real.exp_le_exp.2 hex
      have h2 := (sq_le_sq₀ hr.le (Real.exp_pos x).le).2 hh
      apply nonneg_of_mul_nonneg_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hm : Monotone (g k) := by
      intro x y hxy
      exact add_le_add (Real.exp_le_exp.2 hxy)
        (mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (neg_le_neg hxy)) (le_of_not_ge hk))
    have H := convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      (e := e) (f := fun _ : ℝ => (0 : ℝ)) (g := g k)
      (convexOn_const 0 (convex_Iic e))
      (g_convex k (convex_Ici e) hu)
      (fun _ _ _ _ _ => le_rfl)
      (hm.monotoneOn _)
      (le_antisymm (hu e le_rfl) (hl e le_rfl))
    refine H.congr ?_
    intro x _
    by_cases hx : x ≤ e
    · simp [Set.piecewise,hx,max_eq_left (hl x hx)]
    · simp [Set.piecewise,hx,max_eq_right (hu x (le_of_not_ge hx))]

theorem arccos_half_range {x : ℝ} (hx : 0 ≤ x) :
    Real.arccos x ∈ Icc (0:ℝ) (Real.pi/2) :=
  ⟨Real.arccos_nonneg x, by rw [←Real.arccos_zero]; exact Real.arccos_le_arccos hx⟩

theorem concave_arccos01 : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have xI := arccos_half_range hx.1
  have yI := arccos_half_range hy.1
  have zI := (convex_Icc (0:ℝ) 1) hx hy hu hv huv
  have wI := (convex_Icc (0:ℝ) (Real.pi/2)) xI yI hu hv huv
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (0:ℝ) Real.pi :=
    ⟨ht.1, ht.2.trans (by linarith only [Real.pi_pos])⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (ha _ xI) (ha _ yI) hu hv huv
  rw [Real.cos_arccos (by linarith only [hx.1]) hx.2,
    Real.cos_arccos (by linarith only [hy.1]) hy.2] at hc
  apply (Real.strictAntiOn_cos.le_iff_ge (hb _ (arccos_half_range zI.1)) (hb _ wI)).1
  rw [Real.cos_arccos (by linarith only [zI.1]) zI.2]
  exact hc

def cosarg (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

def angular (a b : ℝ) : ℝ := Real.arccos (max 0 (cosarg a b))

theorem angular_symm (a b : ℝ) : angular a b = angular b a := by
  have H : cosarg a b = cosarg b a := by
    unfold cosarg
    rw [add_comm (a^2) (b^2),mul_assoc 2 a b,mul_assoc 2 b a,mul_comm a b]
  simp only [angular,H]

theorem angular_lower (a b : ℝ) : angular a b ≤ Real.arccos (cosarg a b) :=
  Real.arccos_le_arccos (le_max_right _ _)

theorem angular_log_concave {s : Set ℝ} {b : ℝ} (hb : 0 < b) (hs : Convex ℝ s)
    (hband : ∀ t ∈ s, |Real.exp t-b| ≤ 2) :
    ConcaveOn ℝ s (fun x => angular (Real.exp x) b) := by
  let c : ℝ → ℝ := fun x => max 0 (cosarg (Real.exp x) b)
  have hb' : b ≠ 0 := hb.ne'
  have c0 : 0 ≤ (1:ℝ)/(2*b) := by positivity
  have H : ConvexOn ℝ univ (fun t => (1/(2*b))*max 0 (g (b^2-4) t)) := by
    simpa only [smul_eq_mul] using (clip_g_convex (b^2-4)).smul c0
  have eq (t : ℝ) : (1/(2*b))*max 0 (g (b^2-4) t) = c t := by
    have G : (1/(2*b))*g (b^2-4) t = cosarg (Real.exp t) b := by
      have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      rw [g,cosarg,Real.exp_neg]
      field_simp [hb',ht]
      ring
    unfold c
    by_cases hs' : 0 ≤ g (b^2-4) t
    · rw [max_eq_right hs',←G,max_eq_right (mul_nonneg c0 hs')]
    · have hn := le_of_not_ge hs'
      rw [max_eq_left hn,←G,max_eq_left (mul_nonpos_of_nonneg_of_nonpos c0 hn),mul_zero]
  have hcv : ConvexOn ℝ s c := (H.congr (fun t _ => eq t)).subset (subset_univ _) hs
  have mem (t : ℝ) (ht : t ∈ s) : c t ∈ Icc (0:ℝ) 1 := by
    have hg := hband t ht
    have hp : 0 < 2*Real.exp t*b := by positivity
    have Q : (Real.exp t-b)^2 ≤ (2:ℝ)^2 :=
      sq_le_sq.mpr (by simpa using hg)
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    unfold cosarg
    refine (div_le_iff₀ hp).2 ?_
    nlinarith only [Q]
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  exact (concave_arccos01.2 (mem x hx) (mem y hy) hu hv huv).trans
    (Real.arccos_le_arccos (hcv.2 hx hy hu hv huv))


end
end A023393ClippedCorner


open Set
set_option maxErrors 9

namespace A023393LogAffineTransfer

theorem log_symmetric_bounds {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    2*x ≤ Real.log ((1+x)/(1-x)) ∧
      Real.log ((1+x)/(1-x)) ≤ (2*x)/(1-x^2) := by
  have L := Real.sum_range_le_log_div hx hx1 1
  have L' : x≤(1/2:ℝ)*Real.log ((1+x)/(1-x)) := by
    simpa using L
  have ax : |x|<1 := by simpa only [abs_of_nonneg hx] using hx1
  have U := Real.sum_range_sub_log_div_le ax 0
  have U' : |(1/2:ℝ)*Real.log ((1+x)/(1-x))|≤x/(1-x^2) := by
    simpa [abs_of_nonneg hx] using U
  have Uh := (le_abs_self ((1/2:ℝ)*Real.log ((1+x)/(1-x)))).trans U'
  refine ⟨by linarith only [L'], ?_⟩
  rw [mul_div_assoc]
  linarith only [Uh]

theorem log_ratio_bounds {L U : ℝ} (hL : 0<L) (hLU : L≤U) :
    let q := (U-L)/(U+L)
    2*q ≤ Real.log (U/L) ∧ Real.log (U/L) ≤ (2*q)/(1-q^2) := by
  dsimp only
  let q := (U-L)/(U+L)
  have U0 : 0<U := hL.trans_le hLU
  have S : 0<U+L := add_pos U0 hL
  have p : 0≤q := div_nonneg (sub_nonneg.mpr hLU) S.le
  have q1 : q<1 := (div_lt_one S).mpr (by linarith only [hL])
  have e : (1+q)/(1-q)=U/L := by
    have qd : 1-q≠0 := (sub_pos.mpr q1).ne'
    apply (div_eq_div_iff qd hL.ne').mpr
    change (1+(U-L)/(U+L))*L=U*(1-(U-L)/(U+L))
    field_simp [S.ne']
    ring
  simpa only [e] using log_symmetric_bounds p q1

theorem decreasing_log_secant_tangent
    {f : ℝ → ℝ} {L U R y A B D C : ℝ}
    (hL : 0<L) (hLU : L<U) (hR : 0<R) (hy : y ∈ Icc L U)
    (h : ConcaveOn ℝ (Icc (Real.log L) (Real.log U)) (fun x => f (Real.exp x)))
    (hA : A≤f L) (hB : B≤f U) (hAB : B≤A)
    (hD : 0<D) (hD0 : D≤Real.log (U/L)) (hC : Real.log (R/L)≤C) :
    A-(A-B)*((C+y/R-1)/D) ≤ f y := by
  have U0 : 0<U := hL.trans hLU
  have y0 : 0<y := hL.trans_le hy.1
  have hlogLU : Real.log L < Real.log U := Real.strictMonoOn_log hL U0 hLU
  have liy : Real.log L ≤ Real.log y := Real.strictMonoOn_log.monotoneOn hL y0 hy.1
  have lyi : Real.log y ≤ Real.log U := Real.strictMonoOn_log.monotoneOn y0 U0 hy.2
  let J := Real.log U-Real.log L
  let Y := Real.log y-Real.log L
  let t := Y/J
  have J0 : 0<J := sub_pos.mpr hlogLU
  have Y0 : 0≤Y := sub_nonneg.mpr liy
  have t0 : 0≤t := div_nonneg Y0 J0.le
  have t1 : t≤1 := (div_le_one J0).mpr (by dsimp [J,Y]; linarith only [lyi])
  have Dlo : D≤J := by
    rw [Real.log_div U0.ne' hL.ne'] at hD0
    exact hD0
  have Yupper : Y≤C+y/R-1 := by
    rw [Real.log_div hR.ne' hL.ne'] at hC
    have h' := Real.log_le_sub_one_of_pos (div_pos y0 hR)
    rw [Real.log_div y0.ne' hR.ne'] at h'
    dsimp [Y]
    linarith only [hC,h']
  have threshold : t ≤ (C+y/R-1)/D := by
    have h' := div_le_div_of_nonneg_left Y0 hD Dlo
    exact h'.trans (div_le_div_of_nonneg_right Yupper hD.le)
  have s : (1-t)+t=1 := by ring
  have Mix : (1-t)*Real.log L+t*Real.log U=Real.log y := by
    have p : t*J=Y := by dsimp only [t]; exact div_mul_cancel₀ Y J0.ne'
    calc
      _ = Real.log L+t*J := by dsimp only [J]; ring
      _ = Real.log L+Y := by rw [p]
      _ = _ := by dsimp only [Y]; ring
  have hu : 0≤1-t := sub_nonneg.mpr t1
  have hc := h.2 (show Real.log L∈_ from ⟨le_rfl,hlogLU.le⟩)
      (show Real.log U∈_ from ⟨hlogLU.le,le_rfl⟩) hu t0 s
  simp only [smul_eq_mul,Mix,Real.exp_log hL,Real.exp_log U0,Real.exp_log y0] at hc
  have b : (1-t)*A+t*B≤f y := (add_le_add (mul_le_mul_of_nonneg_left hA hu)
     (mul_le_mul_of_nonneg_left hB t0)).trans hc
  have Δ : A-B≥0 := sub_nonneg.mpr hAB
  have z := mul_le_mul_of_nonneg_left threshold Δ
  nlinarith only [b,z]

end A023393LogAffineTransfer
#print axioms A023393LogAffineTransfer.log_symmetric_bounds
#print axioms A023393LogAffineTransfer.log_ratio_bounds
#print axioms A023393LogAffineTransfer.decreasing_log_secant_tangent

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

namespace A023393SquareLogInstantiation
open Set
open A023393ClippedCorner
open A023393LogAffineTransfer
open A023393AffineEnvelope

noncomputable section

def midpoint (l u : ℝ) : ℝ := (l+u)/2
def ratioLower (l u : ℝ) : ℝ := 2*((u-l)/(u+l))
def ratioUpper (l u : ℝ) : ℝ := let z := (u-l)/(u+l); 2*z/(1-z^2)

def logSlope (l u a b : ℝ) : ℝ :=
  if l=u then 0 else -(a-b)/(midpoint l u*ratioLower l u)

def logIntercept (l u a b : ℝ) : ℝ :=
  if l=u then a else a-(a-b)*((ratioUpper l (midpoint l u)-1)/ratioLower l u)

theorem log_affine_value {l u a b y : ℝ} (E : l≠u) :
    logSlope l u a b*y+logIntercept l u a b =
    a-(a-b)*((ratioUpper l (midpoint l u)+y/midpoint l u-1)/ratioLower l u) := by
  simp only [logSlope,logIntercept,if_neg E,div_eq_mul_inv,mul_inv_rev]
  ring

theorem log_contact_side_bound {l u x y a b : ℝ}
    (l0 : 0<l) (lu : l≤u) (x0 : 0<x) (yBox : y∈Icc l u)
    (gl : x-l≤2) (gu : u-x≤2)
    (ha : a≤angular x l) (hb : b≤angular x u) (hdec : b≤a) :
    logSlope l u a b*y+logIntercept l u a b≤angular x y := by
  rcases lu.eq_or_lt with E | G
  · have ye : y=l := le_antisymm (yBox.2.trans_eq E.symm) yBox.1
    rw [ye]
    simpa only [logSlope,logIntercept,if_pos E,zero_mul,zero_add] using ha
  · have U0 : 0<u := l0.trans G
    have R0 : 0<midpoint l u := by unfold midpoint; positivity
    have RL : l≤midpoint l u := by unfold midpoint; linarith only [G]
    have Dr : 0<ratioLower l u := by
      unfold ratioLower
      exact mul_pos zero_lt_two (div_pos (sub_pos.mpr G) (add_pos U0 l0))
    have logD : ratioLower l u≤Real.log (u/l) := (log_ratio_bounds l0 G.le).1
    have logC : Real.log (midpoint l u/l)≤ratioUpper l (midpoint l u) :=
      (log_ratio_bounds l0 RL).2
    have H := angular_log_concave x0 (convex_Icc (Real.log l) (Real.log u)) (fun t ht => by
      have fL := Real.exp_le_exp.mpr ht.1
      have fU := Real.exp_le_exp.mpr ht.2
      rw [Real.exp_log l0] at fL
      rw [Real.exp_log U0] at fU
      exact abs_le.2 ⟨by linarith only [fL,gl],by linarith only [fU,gu]⟩)
    have H' : ConcaveOn ℝ (Icc (Real.log l) (Real.log u)) (fun t=>angular x (Real.exp t)) :=
      H.congr (fun t _=>angular_symm (Real.exp t) x)
    rw [log_affine_value G.ne]
    exact decreasing_log_secant_tangent l0 G R0 yBox H' ha hb hdec Dr logD logC

theorem square_log_arc_envelope {a b l u s y A B C a₀ a₁ b₀ b₁ : ℝ}
    (a0 : 0<a) (aB : a≤b) (l2 : 2≤l)
    (gl : b-l≤2) (gu : u-a≤2)
    (sum : 4≤a^2+l^2) (antiCap : b^2≤l^2-4)
    (sx : s∈Icc (a^2) (b^2)) (sy : y∈Icc l u)
    (La : a₀≤angular a l) (Ua : a₁≤angular a u) (decA : a₁≤a₀)
    (Lb : b₀≤angular b l) (Ub : b₁≤angular b u) (decB : b₁≤b₀)
    (v00 : A*(a^2)+B*l+C≤logSlope l u a₀ a₁*l+logIntercept l u a₀ a₁)
    (v01 : A*(a^2)+B*u+C≤logSlope l u a₀ a₁*u+logIntercept l u a₀ a₁)
    (v10 : A*(b^2)+B*l+C≤logSlope l u b₀ b₁*l+logIntercept l u b₀ b₁)
    (v11 : A*(b^2)+B*u+C≤logSlope l u b₀ b₁*u+logIntercept l u b₀ b₁) :
    A*s+B*y+C≤angular (Real.sqrt s) y := by
  have b0 := a0.trans_le aB
  have l0 : 0<l := zero_lt_two.trans_le l2
  have lu := sy.1.trans sy.2
  have base (z : ℝ) (hz : z∈Icc l u) :
      ConcaveOn ℝ (Icc (a^2) (b^2)) (fun p => angular (Real.sqrt p) z) := by
    have Z2 : 2≤z := l2.trans hz.1
    have Z0 := l0.trans_le hz.1
    have Zsquare : l^2≤z^2 := (sq_le_sq₀ l0.le Z0.le).2 hz.1
    have Q (p : ℝ) (hp : p∈Icc (a^2) (b^2)) :
        0<p ∧ p≤z^2-4 ∧ 4≤p+z^2 ∧ |Real.sqrt p-z|≤2 := by
      have P0 : 0<p := (sq_pos_of_pos a0).trans_le hp.1
      have w0 : a≤Real.sqrt p := by rw [←Real.sqrt_sq a0.le]; exact Real.sqrt_le_sqrt hp.1
      have w1 : Real.sqrt p≤b := by rw [←Real.sqrt_sq b0.le]; exact Real.sqrt_le_sqrt hp.2
      have L : |Real.sqrt p-z|≤2 :=
        abs_le.mpr ⟨by linarith only [w0,hz.2,gu],by linarith only [w1,hz.1,gl]⟩
      exact ⟨P0,by linarith only [hp.2,Zsquare,antiCap],by linarith only [hp.1,Zsquare,sum],L⟩
    have H := low_square_angle_concave (y:=z) concave_arccos01
      (fun _ _ _ _ D=>Real.arccos_le_arccos D) Z2 (convex_Icc _ _) Q
    apply H.congr
    intro p hp
    have E := Q p hp
    have H0 := raw_cap_in_unit (Real.sqrt_pos.2 E.1) Z0 (by simpa only [Real.sq_sqrt E.1.le] using E.2.2.1) E.2.2.2
    change Real.arccos (cap (Real.sqrt p) z)=Real.arccos (max 0 (cap (Real.sqrt p) z))
    rw [max_eq_right H0.1]
  have LA (t : ℝ) (ht : t∈Icc l u) :
      logSlope l u a₀ a₁*t+logIntercept l u a₀ a₁≤angular (Real.sqrt (a^2)) t := by
    rw [Real.sqrt_sq a0.le]
    exact log_contact_side_bound l0 lu a0 ht (by linarith only [aB,gl]) gu La Ua decA
  have LB (t : ℝ) (ht : t∈Icc l u) :
      logSlope l u b₀ b₁*t+logIntercept l u b₀ b₁≤angular (Real.sqrt (b^2)) t := by
    rw [Real.sqrt_sq b0.le]
    exact log_contact_side_bound l0 lu b0 ht gl (by linarith only [aB,gu]) Lb Ub decB
  exact p_box_from_affine_sides base sx sy LA LB v00 v01 v10 v11

end
end A023393SquareLogInstantiation
#print axioms A023393SquareLogInstantiation.log_affine_value
#print axioms A023393SquareLogInstantiation.log_contact_side_bound
#print axioms A023393SquareLogInstantiation.square_log_arc_envelope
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

namespace A023393LiteralSquareLog
open Set
open A023393AffineEnvelope
open A023393SquareLogInstantiation
open A023393ClippedCorner
open A023393LiteralRealGateBridge
open A023393FourRaySexticFixture
open A023393SignedClosureFixture

noncomputable section

structure Arc where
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

def qnum (p q : Nat) : Int := (p:Int)^2+(q:Int)^2-4000000
def qden (p q : Nat) : Int := 2*(p:Int)*(q:Int)
def pairGate (p q k : Nat) : Bool :=
  if k=0 then true else goodGate (qnum p q) (qden p q) k
def edgeDen (l : Nat) : Int := 8*(l:Int)
def edgeNum (l u a b : Nat) (high : Bool) : Int :=
  (a:Int)*edgeDen l -
    if l=u then 0 else ((a:Int)-(b:Int))*(if high then (u:Int)+7*(l:Int) else (u:Int)-(l:Int))

def cornerCheck (e : Arc) (p a b : Nat) (high : Bool) : Bool :=
  let q := if high then e.y1 else e.y0
  decide ((e.u*(p:Int)^2+e.v*(q:Int)+e.w)*edgeDen e.y0 ≤ e.den*edgeNum e.y0 e.y1 a b high)

def arcOK (e : Arc) : Bool :=
  decide (0<e.den ∧ 0<e.x0 ∧ e.x0≤e.x1 ∧ 2000≤e.y0 ∧ e.y0≤e.y1
    ∧ e.x1≤e.y0+2000 ∧ e.y1≤e.x0+2000 ∧ 4000000≤e.x0^2+e.y0^2 ∧ e.x1^2+4000000≤e.y0^2
    ∧ e.k01≤e.k00 ∧ e.k11≤e.k10) &&
  ((pairGate e.x0 e.y0 e.k00 && (pairGate e.x0 e.y1 e.k01 &&
    (pairGate e.x1 e.y0 e.k10 && pairGate e.x1 e.y1 e.k11))) &&
   (cornerCheck e e.x0 e.k00 e.k01 false && (cornerCheck e e.x0 e.k00 e.k01 true &&
    (cornerCheck e e.x1 e.k10 e.k11 false && cornerCheck e e.x1 e.k10 e.k11 true))))

def μ (p : Nat) : ℝ := (p:ℝ)/1000
def pcoef (n d : Int) : ℝ := (n:ℝ)*1000000*oneTick/(d:ℝ)
def ycoef (n d : Int) : ℝ := (n:ℝ)*1000*oneTick/(d:ℝ)
def constant (n d : Int) : ℝ := (n:ℝ)*oneTick/(d:ℝ)
def tickA (n : Nat) : ℝ := (n:ℝ)*oneTick

theorem ratioUpper_eq {p q : ℝ} (p0 : 0<p) (q0 : 0<q) :
    ratioUpper p q = (q^2-p^2)/(2*q*p) := by
  have h : 0<q+p := add_pos q0 p0
  have D : 1-((q-p)/(q+p))^2=4*q*p/(q+p)^2 := by
    field_simp [h.ne']
    ring
  dsimp [ratioUpper]
  rw [D]
  field_simp [h.ne',p0.ne',q0.ne']
  ring

theorem ratioLower_pos {l u : ℝ} (l0 : 0<l) (E : l<u) : 0<ratioLower l u := by
  exact mul_pos zero_lt_two (div_pos (sub_pos.mpr E) (add_pos (l0.trans E) l0))

theorem ratio_at_endpoint {l u : ℝ} (l0 : 0<l) (E : l<u) (w : Bool) :
    ((ratioUpper l (A023393SquareLogInstantiation.midpoint l u)+(if w then u else l)/A023393SquareLogInstantiation.midpoint l u-1)/ratioLower l u)
      = (if w then u+7*l else u-l)/(8*l) := by
  have u0 := l0.trans E
  have q0 : 0<A023393SquareLogInstantiation.midpoint l u := by unfold A023393SquareLogInstantiation.midpoint; positivity
  have S : 0<u+l := add_pos u0 l0
  have D := ratioLower_pos l0 E
  rw [ratioUpper_eq l0 q0]
  apply (div_eq_iff D.ne').2
  cases w
  · simp only [Bool.false_eq_true,if_false]
    unfold ratioLower A023393SquareLogInstantiation.midpoint
    field_simp [l0.ne',S.ne']
    ring
  · simp only [if_true]
    unfold ratioLower A023393SquareLogInstantiation.midpoint
    field_simp [l0.ne',S.ne']
    ring

theorem literal_log_endpoint {l u a b : Nat} (l0 : 0<l) (lu : l≤u) (w : Bool) :
    ((edgeNum l u a b w:ℝ)/(edgeDen l:ℝ))*oneTick =
    logSlope (μ l) (μ u) (tickA a) (tickA b)*(if w then μ u else μ l)+
      logIntercept (μ l) (μ u) (tickA a) (tickA b) := by
  have L0 : 0<(l:ℝ) := Nat.cast_pos.mpr l0
  rcases lu.eq_or_lt with E | G
  · subst u
    have D0 : (8:ℝ)*(l:ℝ)≠0 := (mul_pos (by norm_num) L0).ne'
    simp [logSlope,logIntercept,edgeNum,edgeDen,tickA]
    field_simp [L0.ne',D0]
    simp
  · have e : μ l<μ u := by
      have h : (l:ℝ)<(u:ℝ) := Nat.cast_lt.mpr G
      unfold μ
      linarith only [h]
    have k : 0<μ l := div_pos L0 (by norm_num)
    rw [log_affine_value e.ne,ratio_at_endpoint k e w]
    have D0 : (8:ℝ)*(l:ℝ)≠0 := (mul_pos (by norm_num) L0).ne'
    cases w
    · simp only [edgeNum,edgeDen,if_neg G.ne,μ,tickA,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
        Int.cast_ofNat,Bool.false_eq_true,if_false]
      field_simp [L0.ne',D0]
    · simp only [edgeNum,edgeDen,if_neg G.ne,μ,tickA,Int.cast_sub,Int.cast_mul,Int.cast_add,
        Int.cast_natCast,Int.cast_ofNat,if_true]
      field_simp [L0.ne',D0]

theorem pair_gate_real {p q k : Nat} (p0 : 0<p) (q0 : 0<q) (G : pairGate p q k=true) :
    tickA k ≤ angular (μ p) (μ q) := by
  by_cases E : k=0
  · subst k
    exact (by simpa only [tickA,Nat.cast_zero,zero_mul,angular] using Real.arccos_nonneg (max 0 (cosarg (μ p) (μ q))))
  · have ok : goodGate (qnum p q) (qden p q) k=true := by
      simpa only [pairGate,if_neg E] using G
    have rp : 0<(p:ℝ) := Nat.cast_pos.mpr p0
    have rq : 0<(q:ℝ) := Nat.cast_pos.mpr q0
    have cap_eq : cosarg (μ p) (μ q)=(qnum p q:ℝ)/(qden p q:ℝ) := by
      unfold cosarg μ qnum qden
      push_cast
      field_simp [rp.ne',rq.ne']
      ring
    have cos := gate_scaled_cosine ok
    have r := tick_range (gate_reflects_exact _ _ _ ok).2.2.1
    have qpos : 0≤(qnum p q:ℝ)/(qden p q:ℝ) := by
      have H := gate_reflects_exact _ _ _ ok
      have J : 0≤(qnum p q:ℝ) := by exact_mod_cast H.1
      exact div_nonneg J (Int.cast_pos.mpr H.2.1).le
    have P := Real.arccos_le_arccos cos
    have J : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
    rw [Real.arccos_cos r.1 r.2] at P
    unfold scale at P
    rw [J] at P
    simpa only [tickA,angular,cap_eq,max_eq_right qpos] using P

theorem checked_log_corner_real (e : Arc) {p a b : Nat} (w : Bool) (D0 : 0<e.den)
    (l0 : 0<e.y0) (lu : e.y0≤e.y1) (C : cornerCheck e p a b w=true) :
    pcoef e.u e.den*(μ p)^2 +
      ycoef e.v e.den*(if w then μ e.y1 else μ e.y0)+constant e.w e.den≤
    logSlope (μ e.y0) (μ e.y1) (tickA a) (tickA b)*(if w then μ e.y1 else μ e.y0)+
      logIntercept (μ e.y0) (μ e.y1) (tickA a) (tickA b) := by
  let y := if w then e.y1 else e.y0
  have Y : μ y = (if w then μ e.y1 else μ e.y0) := by cases w <;> rfl
  have D : 0<(e.den:ℝ) := Int.cast_pos.mpr D0
  have O : (0:Int)<(e.y0:Int) := by exact_mod_cast l0
  have Z : 0<(edgeDen e.y0:ℝ) := Int.cast_pos.mpr (show 0<8*(e.y0:Int) from mul_pos (by decide) O)
  have H : (e.u*(p:Int)^2+e.v*(y:Int)+e.w)*edgeDen e.y0 ≤
      e.den*edgeNum e.y0 e.y1 a b w := of_decide_eq_true C
  have Hr : ((e.u:ℝ)*(p:ℝ)^2+(e.v:ℝ)*(y:ℝ)+(e.w:ℝ))*
        (edgeDen e.y0:ℝ) ≤ (e.den:ℝ)*(edgeNum e.y0 e.y1 a b w:ℝ) := by exact_mod_cast H
  have Q := (div_le_div_iff₀ D Z).2 (by
      simpa only [mul_comm (e.den:ℝ)] using Hr)
  have R := mul_le_mul_of_nonneg_right Q oneTick_pos.le
  rw [literal_log_endpoint l0 lu w] at R
  rw [←Y] at R ⊢
  have M : pcoef e.u e.den*(μ p)^2+ycoef e.v e.den*(μ y)+constant e.w e.den =
      (((e.u:ℝ)*(p:ℝ)^2+(e.v:ℝ)*(y:ℝ)+(e.w:ℝ))/(e.den:ℝ))*oneTick := by
    unfold pcoef ycoef constant μ
    ring
  rw [M]
  exact R

theorem literal_low_real (e : Arc) (ok : arcOK e = true) {s y : ℝ}
    (sx : s∈Icc ((μ e.x0)^2) ((μ e.x1)^2))
    (sy : y∈Icc (μ e.y0) (μ e.y1)) :
    pcoef e.u e.den*s+ycoef e.v e.den*y+constant e.w e.den≤angular (Real.sqrt s) y := by
  have H := Bool.and_eq_true_iff.mp ok
  obtain ⟨D0,X0,X1,Y0,Y1,A,B,S,T,J0,J1⟩ :=
    (of_decide_eq_true H.1 : 0<e.den ∧ 0<e.x0 ∧ e.x0≤e.x1 ∧ 2000≤e.y0 ∧ e.y0≤e.y1
    ∧ e.x1≤e.y0+2000 ∧ e.y1≤e.x0+2000 ∧ 4000000≤e.x0^2+e.y0^2 ∧ e.x1^2+4000000≤e.y0^2
    ∧ e.k01≤e.k00 ∧ e.k11≤e.k10)
  have l0 := (by decide : 0<2000).trans_le Y0
  have u0 := l0.trans_le Y1
  have b0 := X0.trans_le X1
  have a0 : 0<μ e.x0 := div_pos (Nat.cast_pos.mpr X0) (by norm_num)
  have ab : μ e.x0≤μ e.x1 := div_le_div_of_nonneg_right (Nat.cast_le.mpr X1) (by norm_num)
  have cy : (2:ℝ)≤μ e.y0 := by
    have U : (2000:ℝ)≤(e.y0:ℝ) := by exact_mod_cast Y0
    unfold μ
    linarith only [U]
  have Gx : μ e.x1-μ e.y0≤2 := by
    have U : (e.x1:ℝ)≤(e.y0:ℝ)+2000 := by exact_mod_cast A
    unfold μ
    linarith only [U]
  have Gy : μ e.y1-μ e.x0≤2 := by
    have U : (e.y1:ℝ)≤(e.x0:ℝ)+2000 := by exact_mod_cast B
    unfold μ
    linarith only [U]
  have Sz : 4≤(μ e.x0)^2+(μ e.y0)^2 := by
    have U : (4000000:ℝ)≤(e.x0:ℝ)^2+(e.y0:ℝ)^2 := by exact_mod_cast S
    unfold μ
    nlinarith only [U]
  have Tz : (μ e.x1)^2≤(μ e.y0)^2-4 := by
    have U : (e.x1:ℝ)^2+4000000≤(e.y0:ℝ)^2 := by exact_mod_cast T
    unfold μ
    nlinarith only [U]
  have qA : tickA e.k01≤tickA e.k00 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr J0) oneTick_pos.le
  have qB : tickA e.k11≤tickA e.k10 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr J1) oneTick_pos.le
  have P := Bool.and_eq_true_iff.mp H.2
  have K0 := Bool.and_eq_true_iff.mp P.1
  have K1 := Bool.and_eq_true_iff.mp K0.2
  have K2 := Bool.and_eq_true_iff.mp K1.2
  have C0 := Bool.and_eq_true_iff.mp P.2
  have C1 := Bool.and_eq_true_iff.mp C0.2
  have C2 := Bool.and_eq_true_iff.mp C1.2
  exact square_log_arc_envelope a0 ab cy Gx Gy Sz Tz sx sy
    (pair_gate_real X0 l0 K0.1) (pair_gate_real X0 u0 K1.1) qA
    (pair_gate_real b0 l0 K2.1) (pair_gate_real b0 u0 K2.2) qB
    (checked_log_corner_real e false D0 l0 Y1 C0.1)
    (checked_log_corner_real e true D0 l0 Y1 C1.1)
    (checked_log_corner_real e false D0 l0 Y1 C2.1)
    (checked_log_corner_real e true D0 l0 Y1 C2.2)

end
end A023393LiteralSquareLog
#print axioms A023393LiteralSquareLog.ratio_at_endpoint
#print axioms A023393LiteralSquareLog.literal_log_endpoint
#print axioms A023393LiteralSquareLog.checked_log_corner_real
#print axioms A023393LiteralSquareLog.literal_low_real
namespace A023393LiteralSquareLog
open Set
open A023393ClippedCorner

def block0 : List Arc := [
  ⟨0,0,2,1053,1200,3013,3034,342524866640000,(-537985589549100000),1317820206816522420000,1333848569130000,71272,49026,142544,134074⟩,
  ⟨0,1,3,1600,1700,3013,3107,33681697353213,(-247457289330405000),936696128173225455000,1333848569130000,208930,190552,216323,200145⟩,
  ⟨0,1,5,1600,1700,3113,3195,39392994408306,(-282596965749945000),1031341142767827045000,1333848569130000,189332,171959,199078,184002⟩,
  ⟨1,0,2,1053,1200,3013,3034,336910629220000,(-626527727899920000),1592682171552343080000,1333848569130000,71272,49026,142544,134074⟩,
  ⟨1,1,3,1600,1700,3013,3107,38774573708073,(-229578042552705000),868107544966469955000,1333848569130000,208930,190552,216323,200145⟩,
  ⟨1,1,5,1600,1700,3113,3195,48677388842523,(-245232939368340000),888195028727003550000,1333848569130000,189332,171959,199078,184002⟩,
  ⟨2,0,2,1053,1200,3013,3034,11123427920000,(-17470976592300000),42795952964926260000,43316470890000,71272,49026,142544,134074⟩,
  ⟨2,1,4,1600,1700,3013,3100,1236094564761,(-7437985731330000),28206044343951180000,43316470890000,208930,191968,216323,201384⟩,
  ⟨2,1,5,1600,1700,3113,3195,1279279773618,(-9177281082585000),33492601500858885000,43316470890000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block0_pass : block0.all arcOK = true := by decide +kernel

def block1 : List Arc := [
  ⟨3,1,4,1650,1700,3100,3188,(-4092374),(-29499346250),132344292575000,151085000,197002,179820,201384,185327⟩,
  ⟨3,1,5,1650,1700,3113,3195,4092374,(-29747162500),110845345957500,151085000,194541,178395,199078,184002⟩,
  ⟨4,1,4,1600,1700,3013,3188,159993029,(-788426654400),2875077358787200,4451370000,208930,173498,216323,185327⟩,
  ⟨4,5,1,1600,1700,3113,3195,162555939,(-818400660000),2963841859230000,4451370000,189332,171959,199078,184002⟩,
  ⟨5,0,2,1126,1200,2613,3013,381965430000,(-1329172484501400),3978932537478868200,4075466010000,254955,115159,261745,142544⟩,
  ⟨5,1,4,1600,1700,3013,3188,146099281510,(-721846539691200),2633266339442345600,4075466010000,208930,173498,216323,185327⟩,
  ⟨5,1,5,1600,1700,3113,3195,148729809571,(-749289336180000),2713807799178350000,4075466010000,189332,171959,199078,184002⟩,
  ⟨6,1,4,1600,1700,3013,3188,230565755,(-1210816477200),4434771384913600,6724410000,208930,173498,216323,185327⟩,
  ⟨6,1,5,1600,1700,3113,3195,245400211,(-1236307380000),4477710342350000,6724410000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block1_pass : block1.all arcOK = true := by decide +kernel

def block2 : List Arc := [
  ⟨7,0,2,1126,1200,2613,3013,11414685975000,(-101129204514711450),322777173758814008850,289358086710000,254955,115159,261745,142544⟩,
  ⟨7,0,3,1126,1200,2871,3013,9518402355000,(-122365866950250000),389834749916036040000,289358086710000,175209,115159,191333,142544⟩,
  ⟨7,1,4,1600,1700,3013,3188,10373048987210,(-51251104318075200),186961910100406537600,289358086710000,208930,173498,216323,185327⟩,
  ⟨7,1,5,1600,1700,3113,3195,10559816479541,(-53199542868780000),192680353741662850000,289358086710000,189332,171959,199078,184002⟩,
  ⟨8,0,2,1053,1160,3013,3034,192846323670000,(-302885572024200000),736997010267779910000,650367792690000,71272,49026,129019,119239⟩,
  ⟨8,1,4,1600,1700,3013,3100,18559131829581,(-111676373045930000),423494860582622780000,650367792690000,208930,191968,216323,201384⟩,
  ⟨8,1,5,1600,1700,3113,3195,23734482810199,(-119572498080420000),433072729304036150000,650367792690000,189332,171959,199078,184002⟩,
  ⟨9,1,4,1650,1700,3100,3188,(-4092374),(-29499346250),132344292575000,151085000,197002,179820,201384,185327⟩,
  ⟨9,1,5,1650,1700,3113,3195,4092374,(-29747162500),110845345957500,151085000,194541,178395,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block2_pass : block2.all arcOK = true := by decide +kernel

def block3 : List Arc := [
  ⟨10,0,2,1160,1200,3013,3034,150511948125,(-489243717600000),1407090457245000000,1050523320000,129019,119239,142544,134074⟩,
  ⟨10,0,3,1160,1200,3013,3107,(-243200599950),(-582772223880000),2218466599308960000,1050523320000,129019,76873,142544,99777⟩,
  ⟨10,1,4,1600,1700,3013,3188,37659669320,(-186068690438400),678770891615219200,1050523320000,208930,173498,216323,185327⟩,
  ⟨10,1,5,1600,1700,3113,3195,38337734372,(-193142555760000),699531874892200000,1050523320000,189332,171959,199078,184002⟩,
  ⟨11,1,4,1650,1700,3013,3188,134701154,(-813670739800),3038742705602400,4518815000,212895,179820,216323,185327⟩,
  ⟨11,1,5,1650,1700,3113,3195,151238668,(-830800670000),3048550852935000,4518815000,194541,178395,199078,184002⟩,
  ⟨12,1,4,1600,1700,3013,3188,230565755,(-1210816477200),4434771384913600,6724410000,208930,173498,216323,185327⟩,
  ⟨12,1,5,1600,1700,3113,3195,245400211,(-1236307380000),4477710342350000,6724410000,189332,171959,199078,184002⟩,
  ⟨13,0,2,1126,1200,2613,3013,11414685975000,(-101129204514711450),322777173758814008850,289358086710000,254955,115159,261745,142544⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block3_pass : block3.all arcOK = true := by decide +kernel

def block4 : List Arc := [
  ⟨13,0,3,1126,1200,2871,3013,9518402355000,(-122365866950250000),389834749916036040000,289358086710000,175209,115159,191333,142544⟩,
  ⟨13,1,4,1600,1700,3013,3188,10373048987210,(-51251104318075200),186961910100406537600,289358086710000,208930,173498,216323,185327⟩,
  ⟨13,1,5,1600,1700,3113,3195,10559816479541,(-53199542868780000),192680353741662850000,289358086710000,189332,171959,199078,184002⟩,
  ⟨14,1,4,1650,1700,3107,3188,(-15067377),(-108918550000),488252367222500,556267500,195680,179820,200145,185327⟩,
  ⟨14,1,5,1650,1700,3113,3195,15067377,(-109523643750),408112410116250,556267500,194541,178395,199078,184002⟩,
  ⟨15,0,2,1053,1200,2613,3013,9321664880000,(-12908633198751675),31499950566172346775,43316470890000,246263,71272,261745,142544⟩,
  ⟨15,1,4,1600,1700,3013,3100,1138829398308,(-7806922569600000),29598747368707860000,43316470890000,208930,191968,216323,201384⟩,
  ⟨15,1,5,1600,1700,3113,3195,1279279773618,(-9177281082585000),33492601500858885000,43316470890000,189332,171959,199078,184002⟩,
  ⟨16,0,2,1160,1200,2613,3013,5479954425,(-48504537618900),157761255526145700,150074760000,258298,129019,261745,142544⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block4_pass : block4.all arcOK = true := by decide +kernel

def block5 : List Arc := [
  ⟨16,0,3,1160,1200,3013,3107,21501706875,(-83253174840000),241240999231320000,150074760000,129019,76873,142544,99777⟩,
  ⟨16,1,4,1600,1700,3100,3188,4766010560,(-29685810765000),108465143461540000,150074760000,191968,173498,201384,185327⟩,
  ⟨16,1,5,1600,1700,3113,3195,5476819196,(-27591793680000),99933124984600000,150074760000,189332,171959,199078,184002⟩,
  ⟨17,1,4,1600,1700,3013,3188,230565755,(-1210816477200),4434771384913600,6724410000,208930,173498,216323,185327⟩,
  ⟨17,1,5,1600,1700,3113,3195,245400211,(-1236307380000),4477710342350000,6724410000,189332,171959,199078,184002⟩,
  ⟨18,0,2,1126,1200,2613,3013,11414685975000,(-101129204514711450),322777173758814008850,289358086710000,254955,115159,261745,142544⟩,
  ⟨18,0,3,1126,1200,2871,3013,9518402355000,(-122365866950250000),389834749916036040000,289358086710000,175209,115159,191333,142544⟩,
  ⟨18,1,4,1600,1700,3013,3188,10373048987210,(-51251104318075200),186961910100406537600,289358086710000,208930,173498,216323,185327⟩,
  ⟨18,1,5,1600,1700,3113,3195,10559816479541,(-53199542868780000),192680353741662850000,289358086710000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block5_pass : block5.all arcOK = true := by decide +kernel

def block6 : List Arc := [
  ⟨19,1,4,1650,1700,3110,3188,(-7254663),(-52505471250),235287046552500,267832500,195111,179820,199612,185327⟩,
  ⟨19,1,5,1650,1700,3113,3195,7254663,(-52733606250),196498567833750,267832500,194541,178395,199078,184002⟩,
  ⟨20,0,2,1160,1200,3013,3034,(-385099147125),(-1467731152800000),5347047416297400000,3151569960000,129019,119239,142544,134074⟩,
  ⟨20,0,3,1160,1200,3013,3107,451535844375,(-1748316671640000),5066060983857720000,3151569960000,129019,76873,142544,99777⟩,
  ⟨20,1,5,1600,1700,3113,3195,93076366152,(-667710059940000),2436816171853140000,3151569960000,189332,171959,199078,184002⟩,
  ⟨21,1,4,1650,1700,3013,3100,(-64733916),(-436580710000),2000312783470000,2389890000,212895,197002,216323,201384⟩,
  ⟨21,1,5,1650,1700,3113,3195,64733916,(-470546025000),1753371836055000,2389890000,194541,178395,199078,184002⟩,
  ⟨22,1,4,1600,1700,3013,3188,230565755,(-1210816477200),4434771384913600,6724410000,208930,173498,216323,185327⟩,
  ⟨22,1,5,1600,1700,3113,3195,245400211,(-1236307380000),4477710342350000,6724410000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block6_pass : block6.all arcOK = true := by decide +kernel

def block7 : List Arc := [
  ⟨23,0,2,1126,1200,2613,3013,11414685975000,(-101129204514711450),322777173758814008850,289358086710000,254955,115159,261745,142544⟩,
  ⟨23,0,3,1126,1200,2871,3013,9518402355000,(-122365866950250000),389834749916036040000,289358086710000,175209,115159,191333,142544⟩,
  ⟨23,1,4,1600,1700,3013,3188,10373048987210,(-51251104318075200),186961910100406537600,289358086710000,208930,173498,216323,185327⟩,
  ⟨23,1,5,1600,1700,3113,3195,10559816479541,(-53199542868780000),192680353741662850000,289358086710000,189332,171959,199078,184002⟩,
  ⟨24,0,2,1053,1200,3013,3034,18027624560000,(-28315031028900000),69358958253501180000,70202556270000,71272,49026,142544,134074⟩,
  ⟨24,1,4,1600,1700,3013,3107,2040767037267,(-12083054871195000),45689870787708945000,70202556270000,208930,190552,216323,200145⟩,
  ⟨24,5,1,1600,1700,3113,3195,2561967833817,(-12906996808860000),46747106775105450000,70202556270000,189332,171959,199078,184002⟩,
  ⟨25,1,4,1600,1700,3013,3110,4221004858,(-24795614690000),93635552647000000,143927630000,208930,189943,216323,199612⟩,
  ⟨25,5,1,1600,1700,3113,3195,5255975361,(-26461621340000),95830886781770000,143927630000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block7_pass : block7.all arcOK = true := by decide +kernel

def block8 : List Arc := [
  ⟨26,0,2,1106,1160,3013,3034,462400222200000,(-994176403228800000),2648649875734776000000,2134734608160000,105591,92737,129019,119239⟩,
  ⟨26,1,4,1600,1700,3013,3110,62605944053856,(-367768557082080000),1388802516860304000000,2134734608160000,208930,189943,216323,199612⟩,
  ⟨26,5,1,1600,1700,3113,3195,77956626554352,(-27190205820855000),254266757495802765000,2134734608160000,189332,171959,199078,184002⟩,
  ⟨27,1,4,1650,1700,3100,3188,371625804,(-2772938547500),10381312358450000,14201990000,197002,179820,201384,185327⟩,
  ⟨27,5,1,1650,1700,3113,3195,384683156,(-2796233275000),10419462520005000,14201990000,194541,178395,199078,184002⟩,
  ⟨28,1,4,1600,1650,3100,3188,1963054942112,(-9851953904650000),35133666371076680000,50458150600000,191968,173498,197002,179820⟩,
  ⟨28,2,0,1126,1200,3013,3023,8418681700000,(-20062160678560000),55516743721175880000,50458150600000,115159,109850,142544,138568⟩,
  ⟨28,5,1,1600,1650,3113,3195,1998453275456,(-9935332921800000),35301154846274240000,50458150600000,189332,171959,194541,178395⟩,
  ⟨29,1,4,1600,1650,3100,3188,1963054942112,(-9851953904650000),35133666371076680000,50458150600000,191968,173498,197002,179820⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block8_pass : block8.all arcOK = true := by decide +kernel

def block9 : List Arc := [
  ⟨29,2,0,1126,1200,3023,3034,8418681700000,(-28114364093400000),79858554644237200000,50458150600000,109850,103721,138568,134074⟩,
  ⟨29,5,1,1600,1650,3113,3195,1998453275456,(-9935332921800000),35301154846274240000,50458150600000,189332,171959,194541,178395⟩,
  ⟨30,1,4,1600,1700,3013,3100,2936119567744,(-17669469151840000),67006281797167680000,102901386720000,208930,191968,216323,201384⟩,
  ⟨30,2,0,1089,1126,2613,3013,23640135552000,(-35963005644772800),89929516897330334400,102901386720000,250830,96331,254955,115159⟩,
  ⟨30,5,1,1600,1700,3113,3195,3755276970512,(-18918796416960000),68520896786231200000,102901386720000,189332,171959,199078,184002⟩,
  ⟨31,1,4,1600,1700,3100,3188,127191275184,(-647448106020000),2353847769990480000,3548323680000,191968,173498,201384,185327⟩,
  ⟨31,2,0,1089,1126,2613,3013,815177088000,(-1240103642923200),3101017824045873600,3548323680000,250830,96331,254955,115159⟩,
  ⟨31,5,1,1600,1700,3113,3195,129492309328,(-652372290240000),2362789544352800000,3548323680000,189332,171959,199078,184002⟩,
  ⟨32,1,4,1600,1700,3013,3100,208464489309824,(-1254532309780640000),4757446007598905280000,7305998457120000,208930,191968,216323,201384⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block9_pass : block9.all arcOK = true := by decide +kernel

def block10 : List Arc := [
  ⟨32,2,0,1089,1126,2613,3013,1678449624192000,(-2553373400778868800),6384995699710453742400,7305998457120000,250830,96331,254955,115159⟩,
  ⟨32,5,1,1600,1700,3113,3195,266624664906352,(-1343234545604160000),4864983671822415200000,7305998457120000,189332,171959,199078,184002⟩,
  ⟨33,0,3,1089,1126,2871,3013,57877573248000,(-106538418492000000),276523214201231712000,251930981280000,165310,96331,175209,115159⟩,
  ⟨33,1,4,1600,1700,3100,3188,9030580538064,(-45968815527420000),167123191669324080000,251930981280000,191968,173498,201384,185327⟩,
  ⟨33,2,0,1089,1126,2613,3013,57877573248000,(-88047358647547200),220172265507257025600,251930981280000,250830,96331,254955,115159⟩,
  ⟨33,5,1,1600,1700,3113,3195,9193953962288,(-46318432607040000),167758057649048800000,251930981280000,189332,171959,199078,184002⟩,
  ⟨34,1,4,1600,1650,3100,3188,19304871439392,(-96885063925650000),345507860191835880000,496210314600000,191968,173498,197002,179820⟩,
  ⟨34,2,0,1106,1133,3013,3034,118698780200000,(-260746705791000000),691919985694451800000,496210314600000,105591,92737,118233,107198⟩,
  ⟨34,5,1,1600,1650,3113,3195,19652982060096,(-97705021213800000),347154957994299840000,496210314600000,189332,171959,194541,178395⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block10_pass : block10.all arcOK = true := by decide +kernel

def block11 : List Arc := [
  ⟨35,1,4,1600,1650,3100,3188,19786100829264,(-99221729156550000),353800758812691960000,508177870200000,191968,173498,197002,179820⟩,
  ⟨35,2,0,1133,1160,3013,3034,88541853400000,(-267035371317000000),750995682877583000000,508177870200000,118233,107198,129019,119239⟩,
  ⟨35,5,1,1600,1650,3113,3195,20139479902080,(-100061462100600000),355495586927342400000,508177870200000,189332,171959,194541,178395⟩,
  ⟨36,1,4,1600,1650,3013,3188,4352671712,(-21145433400000),75650997240480000,111880600000,208930,173498,212895,179820⟩,
  ⟨36,2,0,1126,1200,2613,3013,17800250000,1964343634500,(-15902411609948500),111880600000,254955,115159,261745,142544⟩,
  ⟨37,1,4,1650,1700,3013,3100,538380179736,(-3533733355630000),13541811449555500000,20579342790000,212895,197002,216323,201384⟩,
  ⟨37,2,0,1091,1200,2613,3013,3713312190000,(-6132695599776975),16003621438725975675,20579342790000,251067,97485,261745,142544⟩,
  ⟨37,5,1,1650,1700,3113,3195,688885821036,(-3783587462220000),13883210866533780000,20579342790000,194541,178395,199078,184002⟩,
  ⟨38,1,4,1650,1700,3100,3188,2480865369532,(-13768437799126250),50703804697218185000,75457590230000,197002,179820,201384,185327⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block11_pass : block11.all arcOK = true := by decide +kernel

def block12 : List Arc := [
  ⟨38,2,0,1091,1200,2613,3013,13615478030000,(-22486550532515575),58679945275328577475,75457590230000,251067,97485,261745,142544⟩,
  ⟨38,5,1,1650,1700,3113,3195,2043887085812,(-14857783559190000),55363317979697310000,75457590230000,194541,178395,199078,184002⟩,
  ⟨39,1,4,1600,1700,3013,3100,208464489309824,(-1254532309780640000),4757446007598905280000,7305998457120000,208930,191968,216323,201384⟩,
  ⟨39,2,0,1089,1126,2613,3013,1678449624192000,(-2553373400778868800),6384995699710453742400,7305998457120000,250830,96331,254955,115159⟩,
  ⟨39,5,1,1600,1700,3113,3195,266624664906352,(-1343234545604160000),4864983671822415200000,7305998457120000,189332,171959,199078,184002⟩,
  ⟨40,0,3,1089,1126,2871,3013,58046644128000,(-106538418492000000),276322709494151232000,251930981280000,165310,96331,175209,115159⟩,
  ⟨40,1,4,1600,1700,3100,3188,9037451383008,(-45968815527420000),167105602306267440000,251930981280000,191968,173498,201384,185327⟩,
  ⟨40,2,0,1089,1126,2613,3013,58741371744000,(-88047358647547200),219147868731082209600,251930981280000,250830,96331,254955,115159⟩,
  ⟨40,5,1,1600,1700,3113,3195,9200061380016,(-46318432607040000),167742422659665120000,251930981280000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block12_pass : block12.all arcOK = true := by decide +kernel

def block13 : List Arc := [
  ⟨41,0,2,1126,1200,3013,3023,61992110700000,(-147730455905760000),408805112855931480000,371555472600000,115159,109850,142544,138568⟩,
  ⟨41,1,4,1600,1650,3107,3188,14455222755552,(-72751478956000000),259369668936204080000,371555472600000,190552,173498,195680,179820⟩,
  ⟨41,5,1,1600,1650,3113,3195,14715883210176,(-73160178787800000),259944867504383040000,371555472600000,189332,171959,194541,178395⟩,
  ⟨42,0,2,1126,1200,3023,3034,681913217700000,(-2277263491565400000),6468542926183213200000,4087110198600000,109850,103721,138568,134074⟩,
  ⟨42,1,4,1600,1650,3107,3188,159007450311072,(-800266268516000000),2853066358298244880000,4087110198600000,190552,173498,195680,179820⟩,
  ⟨42,5,1,1600,1650,3113,3195,161874715311936,(-804761966665800000),2859393542548213440000,4087110198600000,189332,171959,194541,178395⟩,
  ⟨43,1,4,1600,1700,3100,3144,6788821,(-38029345000),140955463740000,211970000,191968,182923,201384,193490⟩,
  ⟨43,5,1,1600,1700,3113,3195,7740759,(-38971460000),141135326630000,211970000,189332,171959,199078,184002⟩,
  ⟨44,0,2,1106,1160,2613,3013,1832268680000,391336408358775,(-2451048036742589075),9431817120000,252793,105591,258298,129019⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block13_pass : block13.all arcOK = true := by decide +kernel

def block14 : List Arc := [
  ⟨44,1,4,1600,1700,3100,3144,302075379216,(-1692153735120000),6271954314575040000,9431817120000,191968,182923,201384,193490⟩,
  ⟨44,5,1,1600,1700,3113,3195,344432812464,(-1734074084160000),6279957493728480000,9431817120000,189332,171959,199078,184002⟩,
  ⟨45,1,4,1600,1700,3144,3188,201127,(-1040782500),3776357900000,5610000,182923,173498,193490,185327⟩,
  ⟨45,5,1,1600,1700,3144,3195,204782,(-1043680000),3774876640000,5610000,182923,171959,193490,184002⟩,
  ⟨46,0,2,1106,1160,2613,3013,16164280000,(-26892462445200),69805829797787600,83207520000,252793,105591,258298,129019⟩,
  ⟨46,1,4,1600,1700,3144,3188,2983115664,(-15436886040000),56010940372800000,83207520000,182923,173498,193490,185327⟩,
  ⟨46,5,1,1600,1700,3144,3195,3037326624,(-15479861760000),55988970324480000,83207520000,182923,171959,193490,184002⟩,
  ⟨47,1,4,1600,1700,3013,3100,208464489309824,(-1254532309780640000),4757446007598905280000,7305998457120000,208930,191968,216323,201384⟩,
  ⟨47,3,0,1089,1126,2871,3013,1678449624192000,(-3089614136268000000),8019173211835719648000,7305998457120000,165310,96331,175209,115159⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block14_pass : block14.all arcOK = true := by decide +kernel

def block15 : List Arc := [
  ⟨47,5,1,1600,1700,3113,3195,266624664906352,(-1343234545604160000),4864983671822415200000,7305998457120000,189332,171959,199078,184002⟩,
  ⟨48,0,2,1089,1126,2613,3013,57877573248000,(-88047358647547200),220172265507257025600,251930981280000,250830,96331,254955,115159⟩,
  ⟨48,1,4,1600,1700,3100,3188,9030580538064,(-45968815527420000),167123191669324080000,251930981280000,191968,173498,201384,185327⟩,
  ⟨48,3,0,1089,1126,2871,3013,57877573248000,(-106538418492000000),276523214201231712000,251930981280000,165310,96331,175209,115159⟩,
  ⟨48,5,1,1600,1700,3113,3195,9193953962288,(-46318432607040000),167758057649048800000,251930981280000,189332,171959,199078,184002⟩,
  ⟨49,0,2,1106,1160,3013,3023,15522225875000,(-35021515943700000),94520146489607800000,76633514100000,105591,99665,129019,124449⟩,
  ⟨49,1,4,1600,1650,3110,3149,2697499696320,(-14774548526100000),53556024960335700000,76633514100000,189943,181873,195111,187592⟩,
  ⟨49,5,1,1600,1650,3113,3195,3037045112640,(-15089325837300000),53608938269119200000,76633514100000,189332,171959,194541,178395⟩,
  ⟨50,0,2,1106,1160,3013,3023,370520800000,(-836009202600000),2256337300622600000,1829341800000,105591,99665,129019,124449⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block15_pass : block15.all arcOK = true := by decide +kernel

def block16 : List Arc := [
  ⟨50,1,4,1600,1650,3149,3188,71169839136,(-364554986400000),1297369870628040000,1829341800000,181873,173498,187592,179820⟩,
  ⟨50,5,1,1600,1650,3149,3195,72453192768,(-365749055100000),1297625086650420000,1829341800000,181873,171959,187592,178395⟩,
  ⟨51,0,2,1106,1160,3023,3034,660493600000,(-2053837468800000),5725805699689400000,3261000600000,99665,92737,124449,119239⟩,
  ⟨51,1,4,1600,1650,3110,3188,126867974112,(-639281540700000),2278855048092480000,3261000600000,189943,173498,195111,179820⟩,
  ⟨51,5,1,1600,1650,3113,3195,129155691456,(-642098971800000),2281436908914240000,3261000600000,189332,171959,194541,178395⟩,
  ⟨52,0,2,1126,1200,2613,3013,729810250000,78393617614000,(-645537583678182000),4587104600000,254955,115159,261745,142544⟩,
  ⟨52,5,1,1600,1650,3113,3195,181677570496,(-903212083800000),3209195895115840000,4587104600000,189332,171959,194541,178395⟩,
  ⟨53,1,4,1600,1700,3013,3100,208464489309824,(-1254532309780640000),4757446007598905280000,7305998457120000,208930,191968,216323,201384⟩,
  ⟨53,3,0,1089,1126,2871,3013,1678449624192000,(-3089614136268000000),8019173211835719648000,7305998457120000,165310,96331,175209,115159⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block16_pass : block16.all arcOK = true := by decide +kernel

def block17 : List Arc := [
  ⟨53,5,1,1600,1700,3113,3195,266624664906352,(-1343234545604160000),4864983671822415200000,7305998457120000,189332,171959,199078,184002⟩,
  ⟨54,0,2,1089,1126,2613,3013,57877573248000,(-88047358647547200),220172265507257025600,251930981280000,250830,96331,254955,115159⟩,
  ⟨54,1,4,1600,1700,3100,3188,9030580538064,(-45968815527420000),167123191669324080000,251930981280000,191968,173498,201384,185327⟩,
  ⟨54,3,0,1089,1126,2871,3013,57877573248000,(-106538418492000000),276523214201231712000,251930981280000,165310,96331,175209,115159⟩,
  ⟨54,5,1,1600,1700,3113,3195,9193953962288,(-46318432607040000),167758057649048800000,251930981280000,189332,171959,199078,184002⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem block17_pass : block17.all arcOK = true := by decide +kernel

def groups : List (List Arc) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17]

def table : List Arc := groups.flatten

set_option maxRecDepth 22000 in
set_option maxHeartbeats 1500000 in
private theorem groups_pass : groups.all (fun g=>g.all arcOK)=true := by
  simp only [groups,List.all_cons,List.all_nil,block0_pass,block1_pass,block2_pass,block3_pass,block4_pass,block5_pass,block6_pass,block7_pass,block8_pass,block9_pass,block10_pass,block11_pass,block12_pass,block13_pass,block14_pass,block15_pass,block16_pass,block17_pass,Bool.and_self]


theorem exact_arc_checks : table.all arcOK=true := A023393ExactArcEndpoints.valid_flatten groups_pass
theorem count : table.length=158 := by decide +kernel

theorem exact_square_log_arc {e : Arc} (M : e∈table) {s y : ℝ}
    (sx : s∈Icc ((μ e.x0)^2) ((μ e.x1)^2))
    (sy : y∈Icc (μ e.y0) (μ e.y1)) :
    pcoef e.u e.den*s+ycoef e.v e.den*y+constant e.w e.den≤angular (Real.sqrt s) y :=
  literal_low_real e (List.all_eq_true.mp exact_arc_checks e M) sx sy

end A023393LiteralSquareLog
#print axioms A023393LiteralSquareLog.exact_arc_checks
#print axioms A023393LiteralSquareLog.count
#print axioms A023393LiteralSquareLog.exact_square_log_arc
