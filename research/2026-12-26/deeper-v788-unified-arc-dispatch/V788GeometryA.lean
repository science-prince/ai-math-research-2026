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

namespace A023393AffineEnvelope
open Set
def clipLo (a d s : ℝ) : ℝ := max a (s-d)
def clipMid (a b c d s : ℝ) : ℝ :=
  max (clipLo a d s) (min b (s-c))
def clipBottom (c s p : ℝ) : ℝ := max c (s-p)

theorem clip_polygon_endpoint_affine {f : ℝ → ℝ → ℝ}
    {a b c d s x y A B C : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (hs : s≤x+y)
    (htop : ConcaveOn ℝ (Icc (clipLo a d s) b) (fun p => f p d))
    (hdiag : ConcaveOn ℝ (Icc (clipLo a d s) (min b (s-c)))
      (fun p => f p (s-p)))
    (hflat : ConcaveOn ℝ (Icc (max (clipLo a d s) (s-c)) b) (fun p => f p c))
    (hvert : ∀ p ∈ Icc (clipLo a d s) b,
      ConcaveOn ℝ (Icc (clipBottom c s p) d) (f p))
    (hTopL : A*(clipLo a d s)+B*d+C≤f (clipLo a d s) d)
    (hTopR : A*b+B*d+C≤f b d)
    (hBotL : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤ f (clipLo a d s) (clipBottom c s (clipLo a d s)))
    (hBotM : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤ f (clipMid a b c d s) (clipBottom c s (clipMid a b c d s)))
    (hBotR : A*b+B*(clipBottom c s b)+C≤f b (clipBottom c s b)) :
    A*x+B*y+C≤f x y := by
  let L := clipLo a d s
  let M := clipMid a b c d s
  have hL : L≤x := max_le hx.1 (by linarith only [hs,hy.2])
  have hY : clipBottom c s x≤y := max_le hy.1 (by linarith only [hs])
  have htopX : A*x+B*d+C≤f x d := by
    have hT := interval_endpoint_affine htop (x:=x) (m:=A) (k:=B*d+C)
      ⟨hL,hx.2⟩ (by linarith only [hTopL]) (by linarith only [hTopR])
    linarith only [hT]
  have hbottomX : A*x+B*(clipBottom c s x)+C≤f x (clipBottom c s x) := by
    by_cases hxc : x≤s-c
    · have hu : x≤min b (s-c) := le_min hx.2 hxc
      have hM : M=min b (s-c) := max_eq_right (hL.trans hu)
      have hb (p : ℝ) (h : p≤s-c) : clipBottom c s p=s-p :=
        max_eq_right (by linarith only [h])
      have H₁ := hBotL
      change A*L+B*clipBottom c s L+C≤f L (clipBottom c s L) at H₁
      rw [hb L (hL.trans hxc)] at H₁
      have H₂ := hBotM
      change A*M+B*clipBottom c s M+C≤f M (clipBottom c s M) at H₂
      rw [hM,hb (min b (s-c)) (min_le_right _ _)] at H₂
      have Z := interval_endpoint_affine hdiag (x:=x) (m:=A-B) (k:=B*s+C)
        ⟨hL,hu⟩ (by change (A-B)*L+(B*s+C)≤f L (s-L); nlinarith only [H₁])
        (by nlinarith only [H₂])
      rw [hb x hxc]
      nlinarith only [Z]
    · have hsx : s-c≤x := (lt_of_not_ge hxc).le
      have hm : s-c≤b := hsx.trans hx.2
      have hM : M=max L (s-c) := by
        dsimp only [M,clipMid,L]
        rw [min_eq_right hm]
      have hb (p : ℝ) (h : s-c≤p) : clipBottom c s p=c :=
        max_eq_left (by linarith only [h])
      have H₁ := hBotM
      change A*M+B*clipBottom c s M+C≤f M (clipBottom c s M) at H₁
      rw [hM,hb (max L (s-c)) (le_max_right _ _)] at H₁
      have H₂ := hBotR
      rw [hb b hm] at H₂
      have hxx : x∈Icc (max L (s-c)) b := ⟨max_le hL hsx,hx.2⟩
      have Z := interval_endpoint_affine hflat (x:=x) (m:=A) (k:=B*c+C)
        hxx (by linarith only [H₁]) (by linarith only [H₂])
      rw [hb x hsx]
      linarith only [Z]
  have H := interval_endpoint_affine (hvert x ⟨hL,hx.2⟩) (x:=y) (m:=B) (k:=A*x+C)
    ⟨hY,hy.2⟩ (by linarith only [hbottomX]) (by linarith only [htopX])
  linarith only [H]

theorem concave_restrict_affine_arg {f : ℝ → ℝ} {I J : Set ℝ} {m k : ℝ}
    (H : ConcaveOn ℝ J f) (CI : Convex ℝ I)
    (map : ∀ p ∈ I, m*p+k∈J) :
    ConcaveOn ℝ I (fun p => f (m*p+k)) := by
  refine ⟨CI, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  have a := H.2 (map x hx) (map y hy) hu hv huv
  simp only [smul_eq_mul] at a
  have m0 : u*(m*x+k)+v*(m*y+k)=m*(u*x+v*y)+k := by
    calc
      _ = m*(u*x+v*y)+k*(u+v) := by ring
      _ = _ := by rw [huv,mul_one]
  rw [m0] at a
  exact a

theorem clip_polygon_sum_envelope {g : ℝ → ℝ}
    {a b c d s x y A B C : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (hg : ConcaveOn ℝ (Icc s (b+d)) g)
    (hTopL : A*(clipLo a d s)+B*d+C≤g (clipLo a d s+d))
    (hTopR : A*b+B*d+C≤g (b+d))
    (hBotL : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤g (clipLo a d s+clipBottom c s (clipLo a d s)))
    (hBotM : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤g (clipMid a b c d s+clipBottom c s (clipMid a b c d s)))
    (hBotR : A*b+B*(clipBottom c s b)+C≤g (b+clipBottom c s b)) :
    A*x+B*y+C ≤ g (x+y) := by
  apply clip_polygon_endpoint_affine (f:=fun p q => g (p+q)) hx hy hs
    ?_ ?_ ?_ ?_ hTopL hTopR hBotL hBotM hBotR
  · have H := concave_restrict_affine_arg (m:=1) (k:=d) hg (convex_Icc (clipLo a d s) b)
      (fun p hp => by
        have h := (le_max_right a (s-d)).trans hp.1
        have hp' := hp.2
        change s≤1*p+d ∧ 1*p+d≤b+d
        constructor <;> linarith only [h,hp'])
    simpa only [one_mul] using H
  · have sd : s∈Icc s (b+d) := ⟨le_rfl,by linarith only [hs,hx.2,hy.2]⟩
    have H := concave_restrict_affine_arg (m:=0) (k:=s) hg
      (convex_Icc (clipLo a d s) (min b (s-c))) (fun p _ => by simpa only [zero_mul,zero_add] using sd)
    have id (p : ℝ) : p+(s-p)=s := by ring
    simpa only [zero_mul,zero_add,id] using H
  · have H := concave_restrict_affine_arg (m:=1) (k:=c) hg
      (convex_Icc (max (clipLo a d s) (s-c)) b)
      (fun p hp => by
        have h := (le_max_right (clipLo a d s) (s-c)).trans hp.1
        have hp' := hp.2
        change s≤1*p+c ∧ 1*p+c≤b+d
        constructor <;> linarith only [h,hp',hy.1,hy.2])
    simpa only [one_mul] using H
  · intro p hp
    have H := concave_restrict_affine_arg (m:=1) (k:=p) hg
      (convex_Icc (clipBottom c s p) d) (fun q hq => by
        have h := (le_max_right c (s-p)).trans hq.1
        have hp' := hp.2
        have hq' := hq.2
        change s≤1*q+p ∧ 1*q+p≤b+d
        constructor <;> linarith only [h,hp',hq'])
    simpa only [one_mul,add_comm] using H

private theorem affine_concave_on {I : Set ℝ} {m k : ℝ} (H : Convex ℝ I) :
    ConcaveOn ℝ I (fun t => m*t+k) := by
  refine ⟨H, ?_⟩
  intro x _ y _ u v _ _ s
  simp only [smul_eq_mul]
  have E : u*(m*x+k)+v*(m*y+k)=m*(u*x+v*y)+k := by
    calc
      _ = m*(u*x+v*y)+k*(u+v) := by ring
      _ = _ := by rw [s,mul_one]
  exact E.le

private theorem concave_clip_diagonal_product (l u s : ℝ) :
    ConcaveOn ℝ (Icc l u) (fun p => p*(s-p)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hs
  simp only [smul_eq_mul]
  have N : 0≤a*b*(x-y)^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have E : ((a*x+b*y)*(s-(a*x+b*y)))-(a*(x*(s-x))+b*(y*(s-y)))
      = a*b*(x-y)^2 := by
    calc
      _ = a*b*(x-y)^2+(1-(a+b))*(a*x^2+b*y^2) := by ring
      _ = _ := by rw [hs,sub_self,zero_mul,add_zero]
  linarith only [E,N]

theorem clip_polygon_min_mul
    {a b c d s x y k : ℝ} (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (hTopL : k≤clipLo a d s*d) (hTopR : k≤b*d)
    (hBotL : k≤clipLo a d s*clipBottom c s (clipLo a d s))
    (hBotM : k≤clipMid a b c d s*clipBottom c s (clipMid a b c d s))
    (hBotR : k≤b*clipBottom c s b) :
    k≤x*y := by
  have T := clip_polygon_endpoint_affine (f:=fun p q => p*q) (A:=0) (B:=0) (C:=k)
    hx hy hs
    (by simpa only [add_zero,mul_comm] using
        (affine_concave_on (m:=d) (k:=0) (convex_Icc (clipLo a d s) b)))
    (concave_clip_diagonal_product _ _ s)
    (by simpa only [add_zero,mul_comm] using
        (affine_concave_on (m:=c) (k:=0) (convex_Icc (max (clipLo a d s) (s-c)) b)))
    (by intro p _; simpa only [add_zero] using
        (affine_concave_on (m:=p) (k:=0) (convex_Icc (clipBottom c s p) d)))
    (by simpa only [zero_mul,zero_add] using hTopL)
    (by simpa only [zero_mul,zero_add] using hTopR)
    (by simpa only [zero_mul,zero_add] using hBotL)
    (by simpa only [zero_mul,zero_add] using hBotM)
    (by simpa only [zero_mul,zero_add] using hBotR)
  simpa only [zero_mul,zero_add] using T

theorem clip_polygon_acute_angle_envelope
    {g : ℝ → ℝ} {a b c d s x y A B C z : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hs : s≤x+y)
    (px : 0<x) (py : 0<y) (z0 : 0<z)
    (hg : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (anti : AntitoneOn g (Icc (0:ℝ) 1))
    (q1 : (b+d-s)/(2*z)≤1)
    (Product : z^2≤x*y)
    (hT₁ : A*(clipLo a d s)+B*d+C ≤ g ((clipLo a d s+d-s)/(2*z)))
    (hT₂ : A*b+B*d+C ≤ g ((b+d-s)/(2*z)))
    (hB₁ : A*(clipLo a d s)+B*(clipBottom c s (clipLo a d s))+C
      ≤ g ((clipLo a d s+clipBottom c s (clipLo a d s)-s)/(2*z)))
    (hB₂ : A*(clipMid a b c d s)+B*(clipBottom c s (clipMid a b c d s))+C
      ≤ g ((clipMid a b c d s+clipBottom c s (clipMid a b c d s)-s)/(2*z)))
    (hB₃ : A*b+B*(clipBottom c s b)+C≤g ((b+clipBottom c s b-s)/(2*z))) :
    A*x+B*y+C ≤ g ((x+y-s)/(2*Real.sqrt x*Real.sqrt y)) := by
  have D : 0<2*z := mul_pos zero_lt_two z0
  have qmem (t : ℝ) (ht : t∈Icc s (b+d)) : (t-s)/(2*z)∈Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) D.le,
      (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) D.le).trans q1⟩
  have affine (t : ℝ) : (1/(2*z))*t+(-s/(2*z))=(t-s)/(2*z) := by
    rw [sub_div]
    ring
  have H := concave_restrict_affine_arg (m:=1/(2*z)) (k:= -s/(2*z)) hg
    (convex_Icc s (b+d)) (fun t ht => by rw [affine]; exact qmem t ht)
  have H' : ConcaveOn ℝ (Icc s (b+d)) (fun t => g ((t-s)/(2*z))) := by
    simpa only [affine] using H
  let u:=Real.sqrt x
  let v:=Real.sqrt y
  have u0 : 0<u := Real.sqrt_pos.2 px
  have v0 : 0<v := Real.sqrt_pos.2 py
  have prod : (u*v)^2=x*y := by
    rw [mul_pow]
    exact congrArg₂ (· * ·) (Real.sq_sqrt px.le) (Real.sq_sqrt py.le)
  have dprod : z≤u*v := by
    have ZZ : z^2≤(u*v)^2 := Product.trans_eq prod.symm
    exact (sq_le_sq₀ z0.le (mul_nonneg u0.le v0.le)).mp ZZ
  have dk : 2*z≤2*u*v := by
    have hh := mul_le_mul_of_nonneg_left dprod (show (0:ℝ)≤2 from zero_le_two)
    nlinarith only [hh]
  have N : 0≤x+y-s := sub_nonneg.mpr hs
  have caple : (x+y-s)/(2*u*v)≤(x+y-s)/(2*z) :=
    div_le_div_of_nonneg_left N D dk
  have S : x+y∈Icc s (b+d) := ⟨hs,add_le_add hx.2 hy.2⟩
  have Ma := qmem _ S
  have Mb : (x+y-s)/(2*u*v)∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg N (mul_nonneg (mul_nonneg zero_le_two u0.le) v0.le),caple.trans Ma.2⟩
  have arc := clip_polygon_sum_envelope hx hy hs H' hT₁ hT₂ hB₁ hB₂ hB₃
  exact arc.trans (anti Mb Ma caple)


end A023393AffineEnvelope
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

namespace A023393LiteralAcute
open Set
open A023393AffineEnvelope
open A023393ClippedCorner
open A023393LiteralRealGateBridge
open A023393SignedClosureFixture
open A023393FourRaySexticFixture

noncomputable section

structure Arc where
  cell : Nat
  src : Nat
  dst : Nat
  a : Int
  b : Int
  c : Int
  d : Int
  z : Int
  u : Int
  v : Int
  w : Int
  den : Int
  top0 : Nat
  top1 : Nat
  bottom0 : Nat
  bottom1 : Nat
  bottom2 : Nat

def first (e : Arc) : Int := max e.a (4000000-e.d)
def mid (e : Arc) : Int := max (first e) (min e.b (4000000-e.c))
def bottom (e : Arc) (p : Int) : Int := max e.c (4000000-p)

def acNum (p q : Int) : Int := (p+q-4000000)*1000000
def acDen (z : Int) : Int := 2*z
def qc (e : Arc) (p q : Int) (t : Nat) : Bool :=
  decide (0<e.z ∧ e.z^2≤p*q*1000000000000 ∧ e.u*p+e.v*q+e.w≤e.den*(t:Int))
  && if t=0 then true else goodGate (acNum p q) (acDen e.z) t

def good (e : Arc) : Bool :=
  decide (0<e.den ∧ acNum e.b e.d≤acDen e.z) &&
  (qc e (first e) e.d e.top0 && (qc e e.b e.d e.top1 &&
   (qc e (first e) (bottom e (first e)) e.bottom0 &&
    (qc e (mid e) (bottom e (mid e)) e.bottom1 &&
      qc e e.b (bottom e e.b) e.bottom2))))

def σ (p : Int) : ℝ := (p:ℝ)/1000000
def ζ (z : Int) : ℝ := (z:ℝ)/1000000000000
def coef (a d : Int) : ℝ := (a:ℝ)*1000000*oneTick/(d:ℝ)
def cen (a d : Int) : ℝ := (a:ℝ)*oneTick/(d:ℝ)

theorem σ_mono : Monotone σ := fun p q H =>
  div_le_div_of_nonneg_right (Int.cast_le.mpr H) (by norm_num)

theorem σ_max (p q : Int) : σ (max p q)=max (σ p) (σ q) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h,max_eq_right (σ_mono h)]
  · rw [max_eq_left h,max_eq_left (σ_mono h)]

theorem σ_min (p q : Int) : σ (min p q)=min (σ p) (σ q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h,min_eq_left (σ_mono h)]
  · rw [min_eq_right h,min_eq_right (σ_mono h)]

theorem σ_sub (p q : Int) : σ (p-q)=σ p-σ q := by
  unfold σ
  rw [Int.cast_sub,sub_div]

theorem σ_four : σ 4000000=4 := by norm_num [σ]

theorem σ_first (e : Arc) : σ (first e)=clipLo (σ e.a) (σ e.d) 4 := by
  simp only [first,clipLo,σ_max,σ_sub,σ_four]

theorem σ_mid (e : Arc) : σ (mid e)=clipMid (σ e.a) (σ e.b) (σ e.c) (σ e.d) 4 := by
  simp only [mid,clipMid,σ_max,σ_min,σ_sub,σ_four,σ_first]

theorem σ_bottom (e : Arc) (p : Int) : σ (bottom e p)=clipBottom (σ e.c) 4 (σ p) := by
  simp only [bottom,clipBottom,σ_max,σ_sub,σ_four]

theorem ac_ratio (p q z : Int) (z0 : 0<z) :
    (σ p+σ q-4)/(2*ζ z) = (acNum p q:ℝ)/(acDen z:ℝ) := by
  have z0' : (0:ℝ)<(z:ℝ) := Int.cast_pos.mpr z0
  unfold σ ζ acNum acDen
  push_cast
  field_simp [z0'.ne']
  ring

theorem real_corner {e : Arc} {p q : Int} {t : Nat} (ok : qc e p q t=true) (d0 : 0<e.den) :
    (0<ζ e.z ∧ (ζ e.z)^2≤σ p*σ q) ∧
    coef e.u e.den*σ p+coef e.v e.den*σ q+cen e.w e.den
      ≤ Real.arccos ((σ p+σ q-4)/(2*ζ e.z)) := by
  have W := Bool.and_eq_true_iff.mp ok
  obtain ⟨Z,P,Wt⟩ := (of_decide_eq_true W.1 :
      0<e.z ∧ e.z^2≤p*q*1000000000000 ∧ e.u*p+e.v*q+e.w≤e.den*(t:Int))
  have z0 : 0<ζ e.z := div_pos (Int.cast_pos.mpr Z) (by norm_num)
  have pR : (e.z:ℝ)^2≤(p:ℝ)*(q:ℝ)*1000000000000 := by exact_mod_cast P
  have pR' : (ζ e.z)^2≤σ p*σ q := by
    unfold ζ σ
    nlinarith only [pR]
  refine ⟨⟨z0,pR'⟩,?_⟩
  have W' : (e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ)≤(e.den:ℝ)*(t:ℝ) := by exact_mod_cast Wt
  have d0' : 0<(e.den:ℝ) := Int.cast_pos.mpr d0
  have T : ((e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ))/(e.den:ℝ)≤(t:ℝ) :=
    (div_le_iff₀ d0').2 (by simpa only [mul_comm (t:ℝ)] using W')
  have Eq : coef e.u e.den*σ p+coef e.v e.den*σ q+cen e.w e.den =
      (((e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ))/(e.den:ℝ))*oneTick := by
    unfold coef σ cen
    ring
  rw [Eq]
  apply (mul_le_mul_of_nonneg_right T oneTick_pos.le).trans
  by_cases E : t=0
  · subst t
    simp only [Nat.cast_zero,zero_mul]
    exact Real.arccos_nonneg _
  · have G : goodGate (acNum p q) (acDen e.z) t=true := by simpa only [if_neg E] using W.2
    have X := (ac_ratio p q e.z Z).le.trans (gate_scaled_cosine G)
    have K := tick_range (gate_reflects_exact _ _ _ G).2.2.1
    have K2 := Real.arccos_le_arccos X
    have M : ((Int.ofNat t:Int):ℝ)=(t:ℝ) := Int.cast_natCast _
    rw [Real.arccos_cos K.1 K.2] at K2
    unfold scale at K2
    rw [M] at K2
    exact K2

theorem acute_real (e : Arc) (G : good e=true) {p q : ℝ}
    (px : p∈Icc (σ e.a) (σ e.b)) (qy : q∈Icc (σ e.c) (σ e.d))
    (p0 : 0<p) (q0 : 0<q) (acute : 4≤p+q) :
    coef e.u e.den*p+coef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) (Real.sqrt q) := by
  have B := Bool.and_eq_true_iff.mp G
  obtain ⟨den0,maxQ⟩ := (of_decide_eq_true B.1 : 0<e.den ∧ acNum e.b e.d≤acDen e.z)
  have T1 := Bool.and_eq_true_iff.mp B.2
  have T2 := Bool.and_eq_true_iff.mp T1.2
  have T3 := Bool.and_eq_true_iff.mp T2.2
  have T4 := Bool.and_eq_true_iff.mp T3.2
  have Z0 := real_corner T1.1 den0
  have Z1 := real_corner T2.1 den0
  have Z2 := real_corner T3.1 den0
  have Z3 := real_corner T4.1 den0
  have Z4 := real_corner T4.2 den0
  have ζ0 := Z0.1.1
  have zi : 0<e.z := (of_decide_eq_true (Bool.and_eq_true_iff.mp T1.1).1 :
    0<e.z ∧ e.z^2≤first e*e.d*1000000000000 ∧ e.u*first e+e.v*e.d+e.w≤e.den*(e.top0:Int)).1
  have D : 0<(acDen e.z:ℝ) := Int.cast_pos.mpr (mul_pos (by decide) zi)
  have U : (σ e.b+σ e.d-4)/(2*ζ e.z)≤1 := by
    rw [ac_ratio e.b e.d e.z zi]
    exact (div_le_one D).2 (Int.cast_le.mpr maxQ)
  rw [σ_first] at Z0
  -- The product and angular lower envelope use exactly the same five literal corners.
  have pr := clip_polygon_min_mul px qy acute
    Z0.1.2 Z1.1.2 (by simpa only [σ_bottom,σ_first] using Z2.1.2)
    (by simpa only [σ_bottom,σ_mid] using Z3.1.2)
    (by simpa only [σ_bottom] using Z4.1.2)
  have V := clip_polygon_acute_angle_envelope px qy acute p0 q0 ζ0 concave_arccos01
    (fun _ _ _ _ L=>Real.arccos_le_arccos L) U pr Z0.2 Z1.2
    (by simpa only [σ_bottom,σ_first] using Z2.2)
    (by simpa only [σ_bottom,σ_mid] using Z3.2)
    (by simpa only [σ_bottom] using Z4.2)
  have hp := Real.sq_sqrt p0.le
  have hq := Real.sq_sqrt q0.le
  have N : 0≤cosarg (Real.sqrt p) (Real.sqrt q) := by
    unfold cosarg
    rw [hp,hq]
    exact div_nonneg (sub_nonneg.mpr acute) (by positivity)
  unfold angular
  rw [max_eq_right N,cosarg,hp,hq]
  exact V

end
end A023393LiteralAcute
#print axioms A023393LiteralAcute.ac_ratio
#print axioms A023393LiteralAcute.real_corner
#print axioms A023393LiteralAcute.acute_real

namespace A023393LiteralAcute
open Set A023393AffineEnvelope A023393ClippedCorner A023393LiteralRealGateBridge
noncomputable section

structure ZeroArc where
  cell : Nat
  src : Nat
  dst : Nat
  a : Int
  b : Int
  c : Int
  d : Int
  u : Int
  v : Int
  w : Int
  den : Int

def μ (q : Int) : ℝ := (q:ℝ)/1000
def ycoef (n d : Int) : ℝ := (n:ℝ)*1000*oneTick/(d:ℝ)

def zcorner (e : ZeroArc) (p q : Int) : Prop := e.u*p+e.v*q+e.w≤0
def zeroOK (e : ZeroArc) : Bool :=
  decide (0<e.den ∧ e.u*e.a+e.v*e.c+e.w≤0 ∧ e.u*e.a+e.v*e.d+e.w≤0 ∧
      e.u*e.b+e.v*e.c+e.w≤0 ∧ e.u*e.b+e.v*e.d+e.w≤0)

theorem zero_corner {e : ZeroArc} {p q : Int} (D : 0<e.den) (H : e.u*p+e.v*q+e.w≤0) :
    coef e.u e.den*σ p+ycoef e.v e.den*μ q+cen e.w e.den≤0 := by
  have Hr : (e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ)≤0 := by exact_mod_cast H
  have D0 : 0<(e.den:ℝ) := Int.cast_pos.mpr D
  have E : coef e.u e.den*σ p+ycoef e.v e.den*μ q+cen e.w e.den =
      (((e.u:ℝ)*(p:ℝ)+(e.v:ℝ)*(q:ℝ)+(e.w:ℝ))/(e.den:ℝ))*oneTick := by
    unfold coef ycoef cen σ μ
    ring
  rw [E]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg Hr D0.le) oneTick_pos.le

theorem zero_arc_real (e : ZeroArc) (ok : zeroOK e=true) {p q : ℝ}
    (hp : p∈Icc (σ e.a) (σ e.b)) (hq : q∈Icc (μ e.c) (μ e.d)) :
    coef e.u e.den*p+ycoef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) q := by
  obtain ⟨D,a,b,c,d⟩ := (of_decide_eq_true ok :
    0<e.den ∧ e.u*e.a+e.v*e.c+e.w≤0 ∧ e.u*e.a+e.v*e.d+e.w≤0 ∧
      e.u*e.b+e.v*e.c+e.w≤0 ∧ e.u*e.b+e.v*e.d+e.w≤0)
  have Q := rectangle_endpoint_affine (f:=fun _ _=>0)
    (fun _ _=>concaveOn_const (0:ℝ) (convex_Icc (σ e.a) (σ e.b)))
    (fun _ _=>concaveOn_const (0:ℝ) (convex_Icc (μ e.c) (μ e.d))) hp hq
    (zero_corner D a) (zero_corner D c) (zero_corner D b) (zero_corner D d)
  exact Q.trans (Real.arccos_nonneg _)

end
end A023393LiteralAcute
#print axioms A023393LiteralAcute.zero_arc_real
namespace A023393LiteralAcute
open Set A023393ClippedCorner

def block0 : List Arc := [
  ⟨0,0,1,1108809,1440000,2560000,2890000,1791061137984,(-118696416960000),(-118696354791126),1141475035904515680000,1333848569130000,500000,470458,500000,500000,500000⟩,
  ⟨1,0,1,1108809,1440000,2560000,2890000,1791061137984,(-118696416960000),(-118696354791126),1141475035904515680000,1333848569130000,500000,470458,500000,500000,500000⟩,
  ⟨2,0,1,1108809,1440000,2560000,2890000,1791061137984,(-3854642880000),(-1867858729590),31327377737682720000,43316470890000,500000,470458,500000,500000,500000⟩,
  ⟨5,0,1,1267876,1440000,2560000,2890000,1861180928503,(-348982672500),(-348971039529),3432757689402090000,4075466010000,486267,471564,500000,500000,500000⟩,
  ⟨8,0,1,1108809,1345600,2560000,2890000,1791061137984,(-57834945630000),(-42147774589298),511055787461234960000,650367792690000,500000,478846,500000,500000,500000⟩,
  ⟨10,0,1,1345600,1440000,2560000,2890000,1889910220089,(-88715804100),(-88323543980),878819190299960000,1050523320000,479940,471993,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block0_pass : block0.all good = true := by decide +kernel

def block1 : List Arc := [
  ⟨15,0,1,1108809,1440000,2560000,2890000,1791061137984,(-3854642880000),(-3854640861078),37069178097683040000,43316470890000,500000,470458,500000,500000,500000⟩,
  ⟨16,0,1,1345600,1440000,2560000,2890000,1889910220089,(-24366481425),(-12646754548),141363538363600000,150074760000,479940,471993,500000,500000,500000⟩,
  ⟨20,0,1,1345600,1440000,2560000,2890000,1889910220089,(-265746789000),(-265744199112),2638154101314480000,3151569960000,479940,471993,500000,500000,500000⟩,
  ⟨24,1,0,1108809,1440000,2560000,2890000,1791061137984,(-6247179840000),(-6247176567954),60077633468658720000,70202556270000,500000,470458,500000,500000,500000⟩,
  ⟨26,1,0,1223236,1345600,2560000,2890000,1842996931170,(-462400222200000),(-462400092665133),2916967833192244569612,2134734608160000,489977,479436,500000,500000,500000⟩,
  ⟨28,0,1,1267876,1440000,2560000,2722500,1864938001650,(-4378213571875),(-4378214913600),42741933022316000000,50458150600000,500000,485900,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block1_pass : block1.all good = true := by decide +kernel

def block2 : List Arc := [
  ⟨29,0,1,1267876,1440000,2560000,2722500,1864938001650,(-4378213571875),(-4378214913600),42741933022316000000,50458150600000,500000,485900,500000,500000,500000⟩,
  ⟨30,0,1,1185921,1267876,2560000,2890000,1826821113781,(-9311410944000),(-9311425653119),88696377323137038756,102901386720000,493130,486013,500000,500000,500000⟩,
  ⟨31,0,1,1185921,1267876,2560000,2890000,1826821113781,(-321083136000),(-321083643211),3058495769763346164,3548323680000,493130,486013,500000,500000,500000⟩,
  ⟨32,0,1,1185921,1267876,2560000,2890000,1826821113781,(-1678449624192000),(-1678449367136145),10366797001952516617455,7305998457120000,493130,486013,500000,500000,500000⟩,
  ⟨33,0,1,1185921,1267876,2560000,2890000,1826821113781,(-415900915980000),(-415900976159103),1789569318976771604772,251930981280000,493130,486013,500000,500000,500000⟩,
  ⟨34,0,1,1223236,1283689,2560000,2722500,1864938001650,(-118698780200000),(-457097299952139),1642095899686452439229,496210314600000,500000,499190,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block2_pass : block2.all good = true := by decide +kernel

def block3 : List Arc := [
  ⟨35,0,1,1283689,1345600,2560000,2722500,1867323901008,(-66426910550000),(-66426861209247),519796443222202107500,508177870200000,499191,493936,500000,500000,500000⟩,
  ⟨36,0,1,1267876,1440000,2560000,2722500,1864938001650,(-9707790625),3739781179,58160447780172500,111880600000,500000,485900,500000,500000,500000⟩,
  ⟨37,0,1,1190281,1440000,2722500,2890000,1828757813664,(-1856166785625),(-1856164573347),17714332048590950625,20579342790000,492759,471063,500000,500000,485627⟩,
  ⟨38,0,1,1190281,1440000,2722500,2890000,1828757813664,(-6805944880625),(-6805936768939),64952550844833485625,75457590230000,492759,471063,500000,500000,485627⟩,
  ⟨39,0,1,1185921,1267876,2560000,2890000,1826821113781,(-1678449624192000),(-1678449367136145),10366797001952516617455,7305998457120000,493130,486013,500000,500000,500000⟩,
  ⟨40,0,1,1185921,1267876,2560000,2890000,1826821113781,(-22796902656000),(-22796938667981),217153199653197577644,251930981280000,493130,486013,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block3_pass : block3.all good = true := by decide +kernel

def block4 : List Arc := [
  ⟨41,1,0,1267876,1440000,2560000,2722500,1864938001650,(-61992110700000),(-61992172825947),433746338142424320000,371555472600000,500000,485900,500000,500000,500000⟩,
  ⟨42,1,0,1267876,1440000,2560000,2722500,1864938001650,(-681913217700000),(-681913901085417),4771209719566667520000,4087110198600000,500000,485900,500000,500000,500000⟩,
  ⟨44,1,0,1223236,1345600,2560000,2890000,1842996931170,(-1832268680000),(-1832268022893),12044981455368938252,9431817120000,489977,479436,500000,500000,500000⟩,
  ⟨46,1,0,1223236,1345600,2560000,2890000,1842996931170,(-7365037500),(-7365047445),71063936398008000,83207520000,489977,479436,500000,500000,500000⟩,
  ⟨47,0,1,1185921,1267876,2560000,2890000,1826821113781,(-661110177024000),(-661111221371449),6297442789942729751676,7305998457120000,493130,486013,500000,500000,500000⟩,
  ⟨48,0,1,1185921,1267876,2560000,2890000,1826821113781,(-415900915980000),(-415900976159103),1789569318976771604772,251930981280000,493130,486013,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block4_pass : block4.all good = true := by decide +kernel

def block5 : List Arc := [
  ⟨49,1,0,1223236,1345600,2560000,2722500,1864938001650,(-15522225875000),(-15522236178669),100405687900058993600,76633514100000,500000,493929,500000,500000,500000⟩,
  ⟨50,1,0,1223236,1345600,2560000,2722500,1864938001650,(-163083009375),(-163083007098),1567002931300867500,1829341800000,500000,493929,500000,500000,500000⟩,
  ⟨51,1,0,1223236,1345600,2560000,2722500,1864938001650,(-290713190625),(-290713186566),2793353051449372500,3261000600000,500000,493929,500000,500000,500000⟩,
  ⟨52,1,0,1267876,1440000,2560000,2722500,1864938001650,(-398019415625),150112998035,2393339446489712500,4587104600000,500000,485900,500000,500000,500000⟩,
  ⟨53,0,1,1185921,1267876,2560000,2890000,1826821113781,(-661110177024000),(-661111221371449),6297442789942729751676,7305998457120000,493130,486013,500000,500000,500000⟩,
  ⟨54,0,1,1185921,1267876,2560000,2890000,1826821113781,(-22796902656000),(-22796938667981),217153199653197577644,251930981280000,493130,486013,500000,500000,500000⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem block5_pass : block5.all good = true := by decide +kernel

def groups : List (List Arc) := [block0,block1,block2,block3,block4,block5]
def table : List Arc := groups.flatten

private theorem groups_pass : groups.all (fun g=>g.all good)=true := by
  simp only [groups,List.all_cons,List.all_nil,block0_pass,block1_pass,block2_pass,block3_pass,block4_pass,block5_pass,Bool.and_self]

def zeroTable : List ZeroArc := [
  ⟨0,1,6,2560000,2890000,3740,3785,0,0,0,1333848569130000⟩,
  ⟨2,1,6,2560000,2890000,3740,3785,0,0,0,43316470890000⟩,
  ⟨15,1,6,2560000,2890000,3740,3785,0,0,0,43316470890000⟩,
  ⟨20,1,6,2560000,2890000,3740,3785,0,0,0,3151569960000⟩,
  ⟨24,6,1,2560000,2890000,3740,3785,0,0,0,70202556270000⟩,
  ⟨35,1,6,2560000,2722500,3740,3785,0,0,0,508177870200000⟩,
  ⟨41,6,1,2560000,2722500,3740,3785,0,0,0,371555472600000⟩,
  ⟨44,6,1,2560000,2890000,3740,3785,0,0,0,9431817120000⟩,
  ⟨46,6,1,2560000,2890000,3740,3785,0,0,0,83207520000⟩]


theorem every_acute_ok : table.all good=true := A023393ExactArcEndpoints.valid_flatten groups_pass

theorem every_zero_ok : zeroTable.all zeroOK=true := by decide +kernel
theorem count_acute : table.length=36 := by decide +kernel
theorem count_zero : zeroTable.length=9 := by decide +kernel

theorem exact_acute_arc {e : Arc} (h : e∈table) {p q : ℝ}
    (hp : p∈Icc (σ e.a) (σ e.b)) (hq : q∈Icc (σ e.c) (σ e.d))
    (p0 : 0<p) (q0 : 0<q) (acute : 4≤p+q) :
    coef e.u e.den*p+coef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) (Real.sqrt q) :=
  acute_real e (List.all_eq_true.mp every_acute_ok e h) hp hq p0 q0 acute

theorem exact_zero_arc {e : ZeroArc} (h : e∈zeroTable) {p q : ℝ}
    (hp : p∈Icc (σ e.a) (σ e.b)) (hq : q∈Icc (μ e.c) (μ e.d)) :
    coef e.u e.den*p+ycoef e.v e.den*q+cen e.w e.den≤angular (Real.sqrt p) q :=
  zero_arc_real e (List.all_eq_true.mp every_zero_ok e h) hp hq

end A023393LiteralAcute
#print axioms A023393LiteralAcute.every_acute_ok
#print axioms A023393LiteralAcute.every_zero_ok
#print axioms A023393LiteralAcute.count_acute
#print axioms A023393LiteralAcute.count_zero
#print axioms A023393LiteralAcute.exact_acute_arc
#print axioms A023393LiteralAcute.exact_zero_arc
