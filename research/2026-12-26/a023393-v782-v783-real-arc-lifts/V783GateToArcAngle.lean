import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Basic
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

namespace A023393ExactArcEndpoints

structure Gate where
  num : Int
  den : Int
  tick : Nat

structure Endpoint where
  affineNum : Int
  affineDen : Int
  floor : Int
  boundNum : Int
  boundDen : Int

def angleDen : Int := 1000000000000000
def lowerPolyDen : Int := 720 * angleDen^6

def lowerPolyNum (k : Nat) : Int :=
  let n : Int := 3141592654 * Int.ofNat k
  lowerPolyDen - 360*n^2*angleDen^4 + 30*n^4*angleDen^2 - n^6

def gateChecked (g : Gate) : Bool :=
  decide (0≤g.num ∧ 0<g.den ∧ g.tick≤500000) &&
   if g.tick=500000 then decide (g.num=0)
   else decide (g.num*lowerPolyDen≤g.den*lowerPolyNum g.tick)

def endpointChecked (e : Endpoint) : Bool :=
  decide (0<e.affineDen ∧ 0<e.boundDen ∧ e.affineNum≤e.floor*e.affineDen
            ∧ e.floor*e.boundDen≤e.boundNum)

theorem endpoint_sound (e : Endpoint) (G : endpointChecked e = true) :
    (e.affineNum:ℝ)/(e.affineDen:ℝ)≤e.floor ∧
      (e.floor:ℝ)≤(e.boundNum:ℝ)/(e.boundDen:ℝ) := by
  have H : 0<e.affineDen ∧ 0<e.boundDen ∧ e.affineNum≤e.floor*e.affineDen
      ∧ e.floor*e.boundDen≤e.boundNum := of_decide_eq_true G
  exact ⟨(div_le_iff₀ (Int.cast_pos.mpr H.1)).2 (by exact_mod_cast H.2.2.1),
    (le_div_iff₀ (Int.cast_pos.mpr H.2.1)).2 (by exact_mod_cast H.2.2.2)⟩

theorem valid_flatten {α : Type} {pass : α→Bool} {blocks : List (List α)}
    (g : blocks.all (fun b=>b.all pass) = true) : blocks.flatten.all pass=true := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have s := Bool.and_eq_true_iff.mp g
    have sb : b.all pass=true := s.1
    rw [List.flatten_cons,List.all_append,sb,ih s.2]
    rfl


def all_gate_checks_0 : List Gate := [
  ⟨0,1,500000⟩,
  ⟨859375000,9328443427,470458⟩,
  ⟨343721,352521,71272⟩,
  ⟨2104655,2129868,49026⟩,
  ⟨2172723,2410400,142544⟩,
  ⟨553763,606800,134074⟩,
  ⟨7638169,9641600,208930⟩,
  ⟨8213449,9942400,190552⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_0_pass : all_gate_checks_0.all gateChecked = true := by decide +kernel

def all_gate_checks_1 : List Gate := [
  ⟨7968169,10244200,216323⟩,
  ⟨8543449,10563800,200145⟩,
  ⟨8250769,9961600,189332⟩,
  ⟨38969,45440,171959⟩,
  ⟨8580769,10584200,199078⟩,
  ⟨121307,144840,184002⟩,
  ⟨7078169,9078169,215375⟩,
  ⟨4912611,6242936,211680⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_1_pass : all_gate_checks_1.all gateChecked = true := by decide +kernel

def all_gate_checks_2 : List Gate := [
  ⟨14283325,18282884,214586⟩,
  ⟨1238735,1571612,211015⟩,
  ⟨7384469,9379469,211477⟩,
  ⟨849233,1069615,208014⟩,
  ⟨1354175,1717244,210818⟩,
  ⟨5137727,6462420,207462⟩,
  ⟨10111775,10139628,23598⟩,
  ⟨7365809,9361391,211721⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_2_pass : all_gate_checks_2.all gateChecked = true := by decide +kernel

def all_gate_checks_3 : List Gate := [
  ⟨5104371,6437704,208576⟩,
  ⟨30789833,31160808,49166⟩,
  ⟨19678369,23285240,179540⟩,
  ⟨10008497,11782705,176950⟩,
  ⟨269275,318648,179567⟩,
  ⟨136895,161241,177199⟩,
  ⟨5136823,5201823,50372⟩,
  ⟨15669097,16016535,66421⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_3_pass : all_gate_checks_3.all gateChecked = true := by decide +kernel

def all_gate_checks_4 : List Gate := [
  ⟨11705923,12499080,114006⟩,
  ⟨5909399,6324735,115997⟩,
  ⟨23130169,25130169,127851⟩,
  ⟨817,992,191968⟩,
  ⟨25,31,201384⟩,
  ⟨14688169,18680600,212004⟩,
  ⟨3703789,4702700,211329⟩,
  ⟨1390979,1754600,208642⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_4_pass : all_gate_checks_4.all gateChecked = true := by decide +kernel

def all_gate_checks_5 : List Gate := [
  ⟨210907,264120,205612⟩,
  ⟨10246723,10360200,47155⟩,
  ⟨101,124,197002⟩,
  ⟨67317,79700,179820⟩,
  ⟨282917,338725,185327⟩,
  ⟨2804423,3424300,194541⟩,
  ⟨357221,421740,178395⟩,
  ⟨3477057,3551432,65258⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_5_pass : all_gate_checks_5.all gateChecked = true := by decide +kernel

def all_gate_checks_6 : List Gate := [
  ⟨545209,637600,173498⟩,
  ⟨1984323,2624323,227088⟩,
  ⟨2080203,2706197,220912⟩,
  ⟨7672109,9672091,208401⟩,
  ⟨3687,4615,205406⟩,
  ⟨1710201,1730599,48920⟩,
  ⟨4330371,5553496,215342⟩,
  ⟨15241513,19210888,208319⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_6_pass : all_gate_checks_6.all gateChecked = true := by decide +kernel

def all_gate_checks_7 : List Gate := [
  ⟨2722000000,64178652707,486267⟩,
  ⟨165000000000,1861180928503,471564⟩,
  ⟨1365215,1961492,254955⟩,
  ⟨275915,295012,115159⟩,
  ⟨4267769,6271200,261745⟩,
  ⟨6355,8613,235845⟩,
  ⟨740045,961147,220275⟩,
  ⟨2322235,2979141,215473⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_7_pass : all_gate_checks_7.all gateChecked = true := by decide +kernel

def all_gate_checks_8 : List Gate := [
  ⟨7225333,9172845,211277⟩,
  ⟨1836839,2155164,175209⟩,
  ⟨5682641,6890400,191333⟩,
  ⟨1840625000,27985330281,478846⟩,
  ⟨6423769,6990160,129019⟩,
  ⟨1637689,1759720,119239⟩,
  ⟨117800000000,1889910220089,479940⟩,
  ⟨55000000000,629970073363,471993⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_8_pass : all_gate_checks_8.all gateChecked = true := by decide +kernel

def all_gate_checks_9 : List Gate := [
  ⟨6999049,7208240,76873⟩,
  ⟨2364483,2485600,99777⟩,
  ⟨3842125,4836196,207757⟩,
  ⟨2600223,3314300,212895⟩,
  ⟨2791983,3417700,195680⟩,
  ⟨1968289,2751489,246263⟩,
  ⟨4145923,5400200,221383⟩,
  ⟨2086423,2711423,220507⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_9_pass : all_gate_checks_9.all gateChecked = true := by decide +kernel

def all_gate_checks_10 : List Gate := [
  ⟨6517897,8348535,214850⟩,
  ⟨761,961,209100⟩,
  ⟨1391123,2020720,258298⟩,
  ⟨145515,184904,211645⟩,
  ⟨13991,17105,195111⟩,
  ⟨85621,105740,199612⟩,
  ⟨10267423,10393620,49653⟩,
  ⟨362405,459836,211055⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_10_pass : all_gate_checks_10.all gateChecked = true := by decide +kernel

def all_gate_checks_11 : List Gate := [
  ⟨7653449,9653449,208611⟩,
  ⟨82321,99520,189943⟩,
  ⟨14750269,18740860,211599⟩,
  ⟨15325549,19325540,208506⟩,
  ⟨6301405,6664756,105591⟩,
  ⟨803549,838901,92737⟩,
  ⟨5661800000,184299693117,489977⟩,
  ⟨11780000000,184299693117,479436⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_11_pass : all_gate_checks_11.all gateChecked = true := by decide +kernel

def all_gate_checks_12 : List Gate := [
  ⟨15263449,19263400,208854⟩,
  ⟨15816793,19810232,205671⟩,
  ⟨1625000000,37298760033,485900⟩,
  ⟨6406405,6807796,109850⟩,
  ⟨2192843,2418400,138568⟩,
  ⟨475759,604600,211684⟩,
  ⟨15301873,19274648,208054⟩,
  ⟨5044783,5051433,16334⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_12_pass : all_gate_checks_12.all gateChecked = true := by decide +kernel

def all_gate_checks_13 : List Gate := [
  ⟨809129,854071,103721⟩,
  ⟨37960500000,1826821113781,493130⟩,
  ⟨78938000000,1826821113781,486013⟩,
  ⟨2006845,2845557,250830⟩,
  ⟨348005,364573,96331⟩,
  ⟨2714281,3126519,165310⟩,
  ⟨20630000,12432920011,499190⟩,
  ⟨3180929,3413729,118233⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_13_pass : all_gate_checks_13.all gateChecked = true := by decide +kernel

def all_gate_checks_14 : List Gate := [
  ⟨589895,625004,107198⟩,
  ⟨64468750,38902581271,499191⟩,
  ⟨709375000,38902581271,493936⟩,
  ⟨1254390625,57148681677,492759⟩,
  ⟨2539062500,57148681677,485627⟩,
  ⟨1718750000,19049560559,471063⟩,
  ⟨669675,950261,251067⟩,
  ⟨3134225,3287183,97485⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_14_pass : all_gate_checks_14.all gateChecked = true := by decide +kernel

def all_gate_checks_15 : List Gate := [
  ⟨674059,855509,211165⟩,
  ⟨2557759,3219495,207753⟩,
  ⟨43983,52400,182923⟩,
  ⟨182807,222700,193490⟩,
  ⟨4987635,6315248,210195⟩,
  ⟨398415,500944,207297⟩,
  ⟨236755,240624,57158⟩,
  ⟨192905,275236,252793⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_15_pass : all_gate_checks_15.all gateChecked = true := by decide +kernel

def all_gate_checks_16 : List Gate := [
  ⟨977885,1263888,218397⟩,
  ⟨37637,44540,179590⟩,
  ⟨6736987,7933360,177086⟩,
  ⟨419777,539400,216117⟩,
  ⟨6361765,6686876,99665⟩,
  ⟨6484129,7013360,124449⟩,
  ⟨227000000,12432920011,493929⟩,
  ⟨8476201,10076800,181873⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_16_pass : all_gate_checks_16.all gateChecked = true := by decide +kernel

def all_gate_checks_17 : List Gate := [
  ⟨2879567,3463900,187592⟩,
  ⟨7108349,9108299,215001⟩,
  ⟨7395989,9392461,211406⟩,
  ⟨7497185,9487937,209986⟩,
  ⟨7784825,9783943,207116⟩,
  ⟨5174395,5261979,58157⟩,
  ⟨7527365,9519427,209697⟩,
  ⟨19903801,23554520,179594⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_17_pass : all_gate_checks_17.all gateChecked = true := by decide +kernel

def all_gate_checks_18 : List Gate := [
  ⟨10121213,11918965,177103⟩,
  ⟨57247,67745,179578⟩,
  ⟨20489569,24133160,177192⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_gate_checks_18_pass : all_gate_checks_18.all gateChecked = true := by decide +kernel

def exactGatesBlocks : List (List Gate) := [all_gate_checks_0,all_gate_checks_1,all_gate_checks_2,all_gate_checks_3,all_gate_checks_4,all_gate_checks_5,all_gate_checks_6,all_gate_checks_7,all_gate_checks_8,all_gate_checks_9,all_gate_checks_10,all_gate_checks_11,all_gate_checks_12,all_gate_checks_13,all_gate_checks_14,all_gate_checks_15,all_gate_checks_16,all_gate_checks_17,all_gate_checks_18]

def exactGates : List Gate := exactGatesBlocks.flatten

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem all_gate_checksBlocks : exactGatesBlocks.all (fun b=>b.all gateChecked) = true := by
  simp only [exactGatesBlocks, List.all_cons, List.all_nil,all_gate_checks_0_pass,all_gate_checks_1_pass,all_gate_checks_2_pass,all_gate_checks_3_pass,all_gate_checks_4_pass,all_gate_checks_5_pass,all_gate_checks_6_pass,all_gate_checks_7_pass,all_gate_checks_8_pass,all_gate_checks_9_pass,all_gate_checks_10_pass,all_gate_checks_11_pass,all_gate_checks_12_pass,all_gate_checks_13_pass,all_gate_checks_14_pass,all_gate_checks_15_pass,all_gate_checks_16_pass,all_gate_checks_17_pass,all_gate_checks_18_pass, Bool.and_self]

theorem all_gate_checks : exactGates.all gateChecked = true := valid_flatten all_gate_checksBlocks

def all_endpoint_checks_0 : List Endpoint := [
  ⟨18393023942,36799,500000,500000,1⟩,
  ⟨499824,1,500000,500000,1⟩,
  ⟨470458,1,470458,470458,1⟩,
  ⟨57476,1,71252,858736561,12052⟩,
  ⟨49006,1,49006,590627769,12052⟩,
  ⟨142524,1,142536,1717851353,12052⟩,
  ⟨134054,1,134066,1615770913,12052⟩,
  ⟨207919,1,208858,1258580297,6026⟩,
  ⟨190480,1,190480,1147834469,6026⟩,
  ⟨216252,1,216259,1303182215,6026⟩,
  ⟨198813,1,200081,1205693587,6026⟩,
  ⟨189274,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨181647,1,183952,572643697,3113⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨215251,1,215375,215375,1⟩,
  ⟨211680,1,211680,211680,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211015,1,211015,211015,1⟩,
  ⟨211376,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨210818,1,210818,210818,1⟩,
  ⟨207456,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨214824,1,215375,215375,1⟩,
  ⟨211680,1,211680,211680,1⟩,
  ⟨211720,1,211721,211721,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_0_pass : all_endpoint_checks_0.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_1 : List Endpoint := [
  ⟨208576,1,208576,208576,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨49166,1,49166,49166,1⟩,
  ⟨179540,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨176977,1,177199,177199,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨18393023942,36799,500000,500000,1⟩,
  ⟨499824,1,500000,500000,1⟩,
  ⟨470458,1,470458,470458,1⟩,
  ⟨58870,1,71252,858736561,12052⟩,
  ⟨49006,1,49006,590627769,12052⟩,
  ⟨142524,1,142536,1717851353,12052⟩,
  ⟨132660,1,134066,1615770913,12052⟩,
  ⟨206659,1,208858,1258580297,6026⟩,
  ⟨190480,1,190480,1147834469,6026⟩,
  ⟨216252,1,216259,1303182215,6026⟩,
  ⟨200073,1,200081,1205693587,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_1_pass : all_endpoint_checks_1.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_2 : List Endpoint := [
  ⟨215251,1,215375,215375,1⟩,
  ⟨211680,1,211680,211680,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211015,1,211015,211015,1⟩,
  ⟨211371,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨210818,1,210818,210818,1⟩,
  ⟨207461,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨214824,1,215375,215375,1⟩,
  ⟨211680,1,211680,211680,1⟩,
  ⟨211720,1,211721,211721,1⟩,
  ⟨208576,1,208576,208576,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨49166,1,49166,49166,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨18393023942,36799,500000,500000,1⟩,
  ⟨484688,1,500000,500000,1⟩,
  ⟨470458,1,470458,470458,1⟩,
  ⟨57476,1,71252,858736561,12052⟩,
  ⟨49006,1,49006,590627769,12052⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_2_pass : all_endpoint_checks_2.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_3 : List Endpoint := [
  ⟨142524,1,142536,1717851353,12052⟩,
  ⟨134054,1,134066,1615770913,12052⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216262,1,216269,5212949899,24104⟩,
  ⟨201323,1,201330,4852860243,24104⟩,
  ⟨189274,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨181647,1,183952,572643697,3113⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨215261,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211328,1,211329,211329,1⟩,
  ⟨215261,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211328,1,211329,211329,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨207692,1,208014,208014,1⟩,
  ⟨208642,1,208642,208642,1⟩,
  ⟨204857,1,205612,205612,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨179540,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨176977,1,177199,177199,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_3_pass : all_endpoint_checks_3.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_4 : List Endpoint := [
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨196941,1,196941,305258599,1550⟩,
  ⟨179759,1,179759,278626499,1550⟩,
  ⟨192404,1,201327,624113773,3100⟩,
  ⟨175222,1,185270,574337073,3100⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216097,1,216097,1302206323,6026⟩,
  ⟨185101,1,185101,1115424427,6026⟩,
  ⟨224566,1,227088,227088,1⟩,
  ⟨220912,1,220912,220912,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨211009,1,211477,211477,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_4_pass : all_endpoint_checks_4.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_5 : List Endpoint := [
  ⟨208014,1,208014,208014,1⟩,
  ⟨208401,1,208401,208401,1⟩,
  ⟨205406,1,205406,205406,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨222398,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199028,1,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨13744101011,27500,500000,500000,1⟩,
  ⟨486267,1,486267,486267,1⟩,
  ⟨499785,1,500000,500000,1⟩,
  ⟨471528,1,471564,471564,1⟩,
  ⟨242939,1,252279,659207615,2613⟩,
  ⟨112483,1,112483,293920667,2613⟩,
  ⟨259071,1,259464,677979635,2613⟩,
  ⟨128615,1,140263,366507422,2613⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_5_pass : all_endpoint_checks_5.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_6 : List Endpoint := [
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨204751,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨184555,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨231986,1,235845,235845,1⟩,
  ⟨227087,1,227088,227088,1⟩,
  ⟨220274,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_6_pass : all_endpoint_checks_6.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_7 : List Endpoint := [
  ⟨208318,1,208319,208319,1⟩,
  ⟨214739,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨252279,1,252279,659207615,2613⟩,
  ⟨112481,1,112483,293920667,2613⟩,
  ⟨259069,1,259464,677979635,2613⟩,
  ⟨119271,1,140263,366507422,2613⟩,
  ⟨174837,1,174837,1003918303,5742⟩,
  ⟨114787,1,114787,659111203,5742⟩,
  ⟨180499,1,191031,243756017,1276⟩,
  ⟨120449,1,142242,181501253,1276⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_7_pass : all_endpoint_checks_7.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_8 : List Endpoint := [
  ⟨208318,1,208319,208319,1⟩,
  ⟨214739,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨118347452386,236791,500000,500000,1⟩,
  ⟨407644304,825,500000,500000,1⟩,
  ⟨478846,1,478846,478846,1⟩,
  ⟨58786,1,71252,858736561,12052⟩,
  ⟨49006,1,49006,590627769,12052⟩,
  ⟨128999,1,129010,777417149,6026⟩,
  ⟨119219,1,119230,718482869,6026⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216262,1,216269,5212949899,24104⟩,
  ⟨201323,1,201330,4852860243,24104⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨215261,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211328,1,211329,211329,1⟩,
  ⟨215261,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211328,1,211329,211329,1⟩,
  ⟨211044,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨208641,1,208642,208642,1⟩,
  ⟨205611,1,205612,205612,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_8_pass : all_endpoint_checks_8.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_9 : List Endpoint := [
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨196941,1,196941,305258599,1550⟩,
  ⟨179759,1,179759,278626499,1550⟩,
  ⟨192404,1,201327,624113773,3100⟩,
  ⟨175222,1,185270,574337073,3100⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨82458461,165,500000,500000,1⟩,
  ⟨479940,1,479940,479940,1⟩,
  ⟨499713,1,500000,500000,1⟩,
  ⟨471968,1,471993,471993,1⟩,
  ⟨129010,1,129010,777417149,6026⟩,
  ⟨119230,1,119230,718482869,6026⟩,
  ⟨142535,1,142536,1717851353,12052⟩,
  ⟨132755,1,134066,1615770913,12052⟩,
  ⟨128815,1,128815,776243063,6026⟩,
  ⟨76669,1,76669,462011267,6026⟩,
  ⟨106961,1,142377,1715930239,12052⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_9_pass : all_endpoint_checks_9.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_10 : List Endpoint := [
  ⟨54815,1,99610,1200502355,12052⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨215147,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨207757,1,207757,207757,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨211090,1,212654,5125832955,24104⟩,
  ⟨179579,1,179579,4328593155,24104⟩,
  ⟨216083,1,216097,1302206323,6026⟩,
  ⟨184572,1,185101,1115424427,6026⟩,
  ⟨193417,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨183947,1,183952,572643697,3113⟩,
  ⟨225265,1,227088,227088,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_10_pass : all_endpoint_checks_10.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_11 : List Endpoint := [
  ⟨220912,1,220912,220912,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211022,1,211721,211721,1⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨208401,1,208401,208401,1⟩,
  ⟨204939,1,205406,205406,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨204751,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨184555,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨231986,1,235845,235845,1⟩,
  ⟨227087,1,227088,227088,1⟩,
  ⟨220274,1,220275,220275,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_11_pass : all_endpoint_checks_11.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_12 : List Endpoint := [
  ⟨215375,1,215375,215375,1⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨214739,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨252279,1,252279,659207615,2613⟩,
  ⟨112481,1,112483,293920667,2613⟩,
  ⟨259069,1,259464,677979635,2613⟩,
  ⟨119271,1,140263,366507422,2613⟩,
  ⟨174837,1,174837,1003918303,5742⟩,
  ⟨114787,1,114787,659111203,5742⟩,
  ⟨180499,1,191031,243756017,1276⟩,
  ⟨120449,1,142242,181501253,1276⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_12_pass : all_endpoint_checks_12.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_13 : List Endpoint := [
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨222399,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨214739,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨195628,1,195628,93510335,478⟩,
  ⟨179768,1,179768,85929255,478⟩,
  ⟨191091,1,200096,10405029,52⟩,
  ⟨175231,1,185278,9634493,52⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨18393023942,36799,500000,500000,1⟩,
  ⟨499824,1,500000,500000,1⟩,
  ⟨470458,1,470458,470458,1⟩,
  ⟨187126,1,242914,634735669,2613⟩,
  ⟨67923,1,67923,177484186,2613⟩,
  ⟨258398,1,259464,677979635,2613⟩,
  ⟨139195,1,140263,366507422,2613⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_13_pass : all_endpoint_checks_13.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_14 : List Endpoint := [
  ⟨207586,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216262,1,216269,5212949899,24104⟩,
  ⟨200582,1,201330,4852860243,24104⟩,
  ⟨189274,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨181647,1,183952,572643697,3113⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221382,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨218404,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨207923,1,208014,208014,1⟩,
  ⟨215368,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208640,1,209100,209100,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨179540,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨176977,1,177199,177199,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_14_pass : all_endpoint_checks_14.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_15 : List Endpoint := [
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨412330001,825,500000,500000,1⟩,
  ⟨479940,1,479940,479940,1⟩,
  ⟨492422,1,500000,500000,1⟩,
  ⟨464613,1,471993,471993,1⟩,
  ⟨255824,1,255824,222822908,871⟩,
  ⟨126543,1,126545,110220899,871⟩,
  ⟨259271,1,259464,677979635,2613⟩,
  ⟨129990,1,140263,366507422,2613⟩,
  ⟨128815,1,128815,776243063,6026⟩,
  ⟨76669,1,76669,462011267,6026⟩,
  ⟨142340,1,142377,1715930239,12052⟩,
  ⟨90194,1,99610,1200502355,12052⟩,
  ⟨190839,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201319,1,201327,624113773,3100⟩,
  ⟨183912,1,185270,574337073,3100⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_15_pass : all_endpoint_checks_15.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_16 : List Endpoint := [
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨204751,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨184555,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨231986,1,235845,235845,1⟩,
  ⟨227087,1,227088,227088,1⟩,
  ⟨220274,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨218701,1,220275,220275,1⟩,
  ⟨211644,1,211645,211645,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨252279,1,252279,659207615,2613⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_16_pass : all_endpoint_checks_16.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_17 : List Endpoint := [
  ⟨112481,1,112483,293920667,2613⟩,
  ⟨259069,1,259464,677979635,2613⟩,
  ⟨119271,1,140263,366507422,2613⟩,
  ⟨174837,1,174837,1003918303,5742⟩,
  ⟨114787,1,114787,659111203,5742⟩,
  ⟨180499,1,191031,243756017,1276⟩,
  ⟨120449,1,142242,181501253,1276⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨218701,1,220275,220275,1⟩,
  ⟨211644,1,211645,211645,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨195063,1,195063,2426584491,12440⟩,
  ⟨179772,1,179772,2236364451,12440⟩,
  ⟨190526,1,199567,496523233,2488⟩,
  ⟨175235,1,185282,460982153,2488⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨49653,1,49653,49653,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_17_pass : all_endpoint_checks_17.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_18 : List Endpoint := [
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨412340014,825,500000,500000,1⟩,
  ⟨479940,1,479940,479940,1⟩,
  ⟨499806,1,500000,500000,1⟩,
  ⟨471980,1,471993,471993,1⟩,
  ⟨129010,1,129010,777417149,6026⟩,
  ⟨119230,1,119230,718482869,6026⟩,
  ⟨117475,1,142536,1717851353,12052⟩,
  ⟨107695,1,134066,1615770913,12052⟩,
  ⟨128815,1,128815,776243063,6026⟩,
  ⟨76669,1,76669,462011267,6026⟩,
  ⟨142340,1,142377,1715930239,12052⟩,
  ⟨90194,1,99610,1200502355,12052⟩,
  ⟨189274,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨181647,1,183952,572643697,3113⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211720,1,211721,211721,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨210931,1,211055,211055,1⟩,
  ⟨211477,1,211477,211477,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_18_pass : all_endpoint_checks_18.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_19 : List Endpoint := [
  ⟨207424,1,208014,208014,1⟩,
  ⟨209688,1,210818,210818,1⟩,
  ⟨205635,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨179540,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨176977,1,177199,177199,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨212837,1,212837,223053843,1048⟩,
  ⟨196944,1,196944,206397979,1048⟩,
  ⟨208300,1,216269,5212949899,24104⟩,
  ⟨192407,1,201330,4852860243,24104⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221382,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212003,1,212004,212004,1⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_19_pass : all_endpoint_checks_19.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_20 : List Endpoint := [
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨214908,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨209100,1,209100,209100,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨204751,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨184555,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨231986,1,235845,235845,1⟩,
  ⟨227087,1,227088,227088,1⟩,
  ⟨220274,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨218701,1,220275,220275,1⟩,
  ⟨211644,1,211645,211645,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨0,1,0,0,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_20_pass : all_endpoint_checks_20.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_21 : List Endpoint := [
  ⟨65258,1,65258,65258,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨252279,1,252279,659207615,2613⟩,
  ⟨112481,1,112483,293920667,2613⟩,
  ⟨259069,1,259464,677979635,2613⟩,
  ⟨119271,1,140263,366507422,2613⟩,
  ⟨174837,1,174837,1003918303,5742⟩,
  ⟨114787,1,114787,659111203,5742⟩,
  ⟨180499,1,191031,243756017,1276⟩,
  ⟨120449,1,142242,181501253,1276⟩,
  ⟨204236,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨216066,1,216097,1302206323,6026⟩,
  ⟨185070,1,185101,1115424427,6026⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨218701,1,220275,220275,1⟩,
  ⟨211644,1,211645,211645,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208318,1,208319,208319,1⟩,
  ⟨57476,1,71252,858736561,12052⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_21_pass : all_endpoint_checks_21.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_22 : List Endpoint := [
  ⟨49006,1,49006,590627769,12052⟩,
  ⟨142524,1,142536,1717851353,12052⟩,
  ⟨134054,1,134066,1615770913,12052⟩,
  ⟨18393023942,36799,500000,500000,1⟩,
  ⟨499824,1,500000,500000,1⟩,
  ⟨470458,1,470458,470458,1⟩,
  ⟨206659,1,208858,1258580297,6026⟩,
  ⟨190480,1,190480,1147834469,6026⟩,
  ⟨216252,1,216259,1303182215,6026⟩,
  ⟨200073,1,200081,1205693587,6026⟩,
  ⟨211371,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨210818,1,210818,210818,1⟩,
  ⟨207461,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨215252,1,215375,215375,1⟩,
  ⟨211720,1,211721,211721,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211054,1,211055,211055,1⟩,
  ⟨195542,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨192432,1,211721,211721,1⟩,
  ⟨208611,1,208611,208611,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨179318,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨177199,1,177199,177199,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_22_pass : all_endpoint_checks_22.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_23 : List Endpoint := [
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨206577,1,208853,5034206981,24104⟩,
  ⟨189866,1,189866,4576544333,24104⟩,
  ⟨216255,1,216255,5212628625,24104⟩,
  ⟨199544,1,199544,4809826681,24104⟩,
  ⟨211370,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨210818,1,210818,210818,1⟩,
  ⟨207462,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨215252,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211055,1,211055,211055,1⟩,
  ⟨214814,1,215375,215375,1⟩,
  ⟨211599,1,211599,211599,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_23_pass : all_endpoint_checks_23.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_24 : List Endpoint := [
  ⟨211721,1,211721,211721,1⟩,
  ⟨208506,1,208506,208506,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨49653,1,49653,49653,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199028,1,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨102505,1,105579,1272447765,12052⟩,
  ⟨92725,1,92725,1117531357,12052⟩,
  ⟨129010,1,129010,777417149,6026⟩,
  ⟨119230,1,119230,718482869,6026⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨627623308099,1320000,489977,489977,1⟩,
  ⟨19999999703,40000,500000,500000,1⟩,
  ⟨592636708099,1320000,479436,479436,1⟩,
  ⟨206577,1,208853,5034206981,24104⟩,
  ⟨189866,1,189866,4576544333,24104⟩,
  ⟨216255,1,216255,5212628625,24104⟩,
  ⟨199544,1,199544,4809826681,24104⟩,
  ⟨211370,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨210818,1,210818,210818,1⟩,
  ⟨207462,1,207462,207462,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_24_pass : all_endpoint_checks_24.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_25 : List Endpoint := [
  ⟨215252,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨214586,1,214586,214586,1⟩,
  ⟨211055,1,211055,211055,1⟩,
  ⟨214814,1,215375,215375,1⟩,
  ⟨211599,1,211599,211599,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨208506,1,208506,208506,1⟩,
  ⟨2767127,16,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨2959943,16,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨196941,1,196941,305258599,1550⟩,
  ⟨179759,1,179759,278626499,1550⟩,
  ⟨201324,1,201327,624113773,3100⟩,
  ⟨184142,1,185270,574337073,3100⟩,
  ⟨218311,1,220507,220507,1⟩,
  ⟨214849,1,214850,214850,1⟩,
  ⟨211476,1,211477,211477,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_25_pass : all_endpoint_checks_25.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_26 : List Endpoint := [
  ⟨208014,1,208014,208014,1⟩,
  ⟨224567,1,227088,227088,1⟩,
  ⟨220912,1,220912,220912,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211720,1,211721,211721,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨208854,1,208854,208854,1⟩,
  ⟨205169,1,205671,205671,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨194486,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199023,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨344247997025,688496,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨485900,1,485900,485900,1⟩,
  ⟨190614,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨196936,1,196941,305258599,1550⟩,
  ⟨179754,1,179759,278626499,1550⟩,
  ⟨113823,1,115156,1387869723,12052⟩,
  ⟨109847,1,109847,1323885655,12052⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_26_pass : all_endpoint_checks_26.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_27 : List Endpoint := [
  ⟨142541,1,142542,429480102,3013⟩,
  ⟨138565,1,138566,417500414,3013⟩,
  ⟨211949,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨211684,1,211684,211684,1⟩,
  ⟨208054,1,208054,208054,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨344247997025,688496,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨485900,1,485900,485900,1⟩,
  ⟨190614,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨196936,1,196941,305258599,1550⟩,
  ⟨179754,1,179759,278626499,1550⟩,
  ⟨109847,1,109847,2656544981,24184⟩,
  ⟨103718,1,103718,2508321245,24184⟩,
  ⟨138565,1,138565,1675539539,12092⟩,
  ⟨132436,1,134071,1621198091,12092⟩,
  ⟨211684,1,211684,211684,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_27_pass : all_endpoint_checks_27.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_28 : List Endpoint := [
  ⟨208054,1,208054,208054,1⟩,
  ⟨211329,1,211329,211329,1⟩,
  ⟨207699,1,207757,207757,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨527999987629,1056000,500000,500000,1⟩,
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216261,1,216269,5212949899,24104⟩,
  ⟨201322,1,201330,4852860243,24104⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_28_pass : all_endpoint_checks_28.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_29 : List Endpoint := [
  ⟨212004,1,212004,212004,1⟩,
  ⟨3089061,16,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨3050629,16,208642,208642,1⟩,
  ⟨205612,1,205612,205612,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨527999987629,1056000,500000,500000,1⟩,
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨189489,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201318,1,201327,624113773,3100⟩,
  ⟨185261,1,185270,574337073,3100⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨219027,1,221383,221383,1⟩,
  ⟨215342,1,215342,215342,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_29_pass : all_endpoint_checks_29.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_30 : List Endpoint := [
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨169860496493,352000,493130,493130,1⟩,
  ⟨35199999797,70400,500000,500000,1⟩,
  ⟨163233040493,352000,486013,486013,1⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216261,1,216269,5212949899,24104⟩,
  ⟨201322,1,201330,4852860243,24104⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨231988,1,235845,235845,1⟩,
  ⟨227088,1,227088,227088,1⟩,
  ⟨220275,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨214740,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_30_pass : all_endpoint_checks_30.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_31 : List Endpoint := [
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨206444,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨197065,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨175999993109,352000,500000,500000,1⟩,
  ⟨164852856031,440000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨105322781031,440000,486013,486013,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174782,1,174837,1003918303,5742⟩,
  ⟨114732,1,114787,659111203,5742⟩,
  ⟨189489,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201318,1,201327,624113773,3100⟩,
  ⟨185261,1,185270,574337073,3100⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨214740,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨219027,1,221383,221383,1⟩,
  ⟨215342,1,215342,215342,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_31_pass : all_endpoint_checks_31.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_32 : List Endpoint := [
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨25975167232737199,52392600000,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨1285176979849,2600000,499190,499190,1⟩,
  ⟨190614,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨196936,1,196941,305258599,1550⟩,
  ⟨179754,1,179759,278626499,1550⟩,
  ⟨103760,1,105579,1272447765,12052⟩,
  ⟨92725,1,92725,1117531357,12052⟩,
  ⟨118221,1,118223,2849656497,24104⟩,
  ⟨107186,1,107188,2583668857,24104⟩,
  ⟨211891,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨211329,1,211329,211329,1⟩,
  ⟨207757,1,207757,207757,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_32_pass : all_endpoint_checks_32.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_33 : List Endpoint := [
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨1299999999729,2600000,500000,500000,1⟩,
  ⟨499191,1,499191,499191,1⟩,
  ⟨12999999841,26000,500000,500000,1⟩,
  ⟨1964393,4,493936,493936,1⟩,
  ⟨190614,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨196941,1,196941,305258599,1550⟩,
  ⟨179759,1,179759,278626499,1550⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨118223,1,118223,2849656497,24104⟩,
  ⟨107188,1,107188,2583668857,24104⟩,
  ⟨129010,1,129010,777417149,6026⟩,
  ⟨117975,1,119230,718482869,6026⟩,
  ⟨211891,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨211329,1,211329,211329,1⟩,
  ⟨207757,1,207757,207757,1⟩,
  ⟨47155,1,47155,47155,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_33_pass : all_endpoint_checks_33.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_34 : List Endpoint := [
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194487,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨179318,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨177199,1,177199,177199,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨344247997025,688496,500000,500000,1⟩,
  ⟨7687491,16,500000,500000,1⟩,
  ⟨485900,1,485900,485900,1⟩,
  ⟨206315,1,208672,628731015,3013⟩,
  ⟨173240,1,173240,521974399,3013⟩,
  ⟨212637,1,212654,5125832955,24104⟩,
  ⟨179562,1,179579,4328593155,24104⟩,
  ⟨105460,1,252279,659207615,2613⟩,
  ⟨112483,1,112483,293920667,2613⟩,
  ⟨132845,1,259464,677979635,2613⟩,
  ⟨139868,1,140263,366507422,2613⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_34_pass : all_endpoint_checks_34.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_35 : List Endpoint := [
  ⟨222398,1,227088,227088,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨334999991111,670000,500000,500000,1⟩,
  ⟨492759,1,492759,492759,1⟩,
  ⟨1997751909529,3995504,500000,500000,1⟩,
  ⟨7765491,16,485627,485627,1⟩,
  ⟨7523767,16,471063,471063,1⟩,
  ⟨211883,1,212837,223053843,1048⟩,
  ⟨196944,1,196944,206397979,1048⟩,
  ⟨216265,1,216269,5212949899,24104⟩,
  ⟨201326,1,201330,4852860243,24104⟩,
  ⟨213747,1,248128,16624589,67⟩,
  ⟨94546,1,94546,6334595,67⟩,
  ⟨258806,1,259464,677979635,2613⟩,
  ⟨139605,1,140263,366507422,2613⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨211044,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨208642,1,208642,208642,1⟩,
  ⟨205612,1,205612,205612,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨224754,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨193417,1,194487,1210881273,6226⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_35_pass : all_endpoint_checks_35.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_36 : List Endpoint := [
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199024,1,199028,619575285,3113⟩,
  ⟨183948,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨334999991111,670000,500000,500000,1⟩,
  ⟨492759,1,492759,492759,1⟩,
  ⟨1997751909529,3995504,500000,500000,1⟩,
  ⟨7765491,16,485627,485627,1⟩,
  ⟨7523767,16,471063,471063,1⟩,
  ⟨195816,1,196941,305258599,1550⟩,
  ⟨179759,1,179759,278626499,1550⟩,
  ⟨201323,1,201327,624113773,3100⟩,
  ⟨185266,1,185270,574337073,3100⟩,
  ⟨213747,1,248128,16624589,67⟩,
  ⟨94546,1,94546,6334595,67⟩,
  ⟨258806,1,259464,677979635,2613⟩,
  ⟨139605,1,140263,366507422,2613⟩,
  ⟨219027,1,221383,221383,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨194487,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨199024,1,199028,619575285,3113⟩,
  ⟨182878,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_36_pass : all_endpoint_checks_36.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_37 : List Endpoint := [
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨169860496493,352000,493130,493130,1⟩,
  ⟨35199999797,70400,500000,500000,1⟩,
  ⟨163233040493,352000,486013,486013,1⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216261,1,216269,5212949899,24104⟩,
  ⟨201322,1,201330,4852860243,24104⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨231988,1,235845,235845,1⟩,
  ⟨227088,1,227088,227088,1⟩,
  ⟨220275,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨214740,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨206444,1,227088,227088,1⟩,
  ⟨221383,1,221383,221383,1⟩,
  ⟨197065,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨527999987629,1056000,500000,500000,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_37_pass : all_endpoint_checks_37.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_38 : List Endpoint := [
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174837,1,174837,1003918303,5742⟩,
  ⟨114787,1,114787,659111203,5742⟩,
  ⟨189489,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201327,1,201327,624113773,3100⟩,
  ⟨185270,1,185270,574337073,3100⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨252279,1,252279,659207615,2613⟩,
  ⟨112483,1,112483,293920667,2613⟩,
  ⟨214740,1,215473,215473,1⟩,
  ⟨211277,1,211277,211277,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨219027,1,221383,221383,1⟩,
  ⟨215342,1,215342,215342,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199028,1,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_38_pass : all_endpoint_checks_38.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_39 : List Endpoint := [
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨113823,1,115156,1387869723,12052⟩,
  ⟨109847,1,109847,1323885655,12052⟩,
  ⟨142541,1,142542,429480102,3013⟩,
  ⟨138565,1,138566,417500414,3013⟩,
  ⟨344247981293,688496,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨7566203,16,485900,485900,1⟩,
  ⟨189302,1,190496,2367489569,12428⟩,
  ⟨173442,1,173442,2155542457,12428⟩,
  ⟨195624,1,195628,93510335,478⟩,
  ⟨179764,1,179768,85929255,478⟩,
  ⟨211426,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨211165,1,211165,211165,1⟩,
  ⟨207753,1,207753,207753,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨179318,1,179540,179540,1⟩,
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨177199,1,177199,177199,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_39_pass : all_endpoint_checks_39.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_40 : List Endpoint := [
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨109847,1,109847,2656544981,24184⟩,
  ⟨103718,1,103718,2508321245,24184⟩,
  ⟨138565,1,138565,1675539539,12092⟩,
  ⟨132436,1,134071,1621198091,12092⟩,
  ⟨344247981293,688496,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨7566203,16,485900,485900,1⟩,
  ⟨189302,1,190496,2367489569,12428⟩,
  ⟨173442,1,173442,2155542457,12428⟩,
  ⟨195624,1,195628,93510335,478⟩,
  ⟨179764,1,179768,85929255,478⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨127851,1,127851,127851,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_40_pass : all_endpoint_checks_40.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_41 : List Endpoint := [
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨190800,1,191951,238020421,1240⟩,
  ⟨182906,1,182906,226804621,1240⟩,
  ⟨201369,1,201369,624246983,3100⟩,
  ⟨193475,1,193475,599775583,3100⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨224566,1,227088,227088,1⟩,
  ⟨220912,1,220912,220912,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨211752,1,212004,212004,1⟩,
  ⟨210195,1,210195,210195,1⟩,
  ⟨208854,1,208854,208854,1⟩,
  ⟨207297,1,207297,207297,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199028,1,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_41_pass : all_endpoint_checks_41.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_42 : List Endpoint := [
  ⟨66421,1,66421,66421,1⟩,
  ⟨1378841,16,249976,653188009,2613⟩,
  ⟨102774,1,102774,268549183,2613⟩,
  ⟨1759177,16,255824,222822908,871⟩,
  ⟨126545,1,126545,110220899,871⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨57360270677,120000,489977,489977,1⟩,
  ⟨19999999659,40000,500000,500000,1⟩,
  ⟨54507750677,120000,479436,479436,1⟩,
  ⟨190800,1,191951,238020421,1240⟩,
  ⟨182906,1,182906,226804621,1240⟩,
  ⟨201369,1,201369,624246983,3100⟩,
  ⟨193475,1,193475,599775583,3100⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨224566,1,227088,227088,1⟩,
  ⟨220912,1,220912,220912,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨211752,1,212004,212004,1⟩,
  ⟨210195,1,210195,210195,1⟩,
  ⟨208854,1,208854,208854,1⟩,
  ⟨207297,1,207297,207297,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199028,1,199028,619575285,3113⟩,
  ⟨183952,1,183952,572643697,3113⟩,
  ⟨179318,1,179540,179540,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_42_pass : all_endpoint_checks_42.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_43 : List Endpoint := [
  ⟨176950,1,176950,176950,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨177199,1,177199,177199,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨181644,1,182906,1150116149,6288⟩,
  ⟨173481,1,173481,1090851749,6288⟩,
  ⟨193475,1,193475,405525109,2096⟩,
  ⟨185312,1,185312,388415461,2096⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨181424,1,182900,383360011,2096⟩,
  ⟨171936,1,171936,360379467,2096⟩,
  ⟨193470,1,193470,101378679,524⟩,
  ⟨183982,1,183982,96406967,524⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_43_pass : all_endpoint_checks_43.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_44 : List Endpoint := [
  ⟨127851,1,127851,127851,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨232053,1,249976,653188009,2613⟩,
  ⟨102774,1,102774,268549183,2613⟩,
  ⟨255824,1,255824,222822908,871⟩,
  ⟨126545,1,126545,110220899,871⟩,
  ⟨3999999883,8000,500000,500000,1⟩,
  ⟨53897469,110,489977,489977,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨421648527,880,479436,479436,1⟩,
  ⟨181644,1,182906,1150116149,6288⟩,
  ⟨173481,1,173481,1090851749,6288⟩,
  ⟨193475,1,193475,405525109,2096⟩,
  ⟨185312,1,185312,388415461,2096⟩,
  ⟨217031,1,218397,218397,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨210195,1,210195,210195,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨181424,1,182900,383360011,2096⟩,
  ⟨171936,1,171936,360379467,2096⟩,
  ⟨193470,1,193470,101378679,524⟩,
  ⟨183982,1,183982,96406967,524⟩,
  ⟨179590,1,179590,179590,1⟩,
  ⟨177086,1,177086,177086,1⟩,
  ⟨179567,1,179567,179567,1⟩,
  ⟨177063,1,177199,177199,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨0,1,0,0,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_44_pass : all_endpoint_checks_44.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_45 : List Endpoint := [
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨57158,1,57158,57158,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨527999987629,1056000,500000,500000,1⟩,
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216261,1,216269,5212949899,24104⟩,
  ⟨201322,1,201330,4852860243,24104⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174782,1,174837,1003918303,5742⟩,
  ⟨114732,1,114787,659111203,5742⟩,
  ⟨231988,1,235845,235845,1⟩,
  ⟨227088,1,227088,227088,1⟩,
  ⟨220275,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨219488,1,220275,220275,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_45_pass : all_endpoint_checks_45.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_46 : List Endpoint := [
  ⟨216117,1,216117,216117,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨175999993109,352000,500000,500000,1⟩,
  ⟨164852856031,440000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨105322781031,440000,486013,486013,1⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨189489,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201318,1,201327,624113773,3100⟩,
  ⟨185261,1,185270,574337073,3100⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174782,1,174837,1003918303,5742⟩,
  ⟨114732,1,114787,659111203,5742⟩,
  ⟨215330,1,216117,216117,1⟩,
  ⟨211645,1,211645,211645,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_46_pass : all_endpoint_checks_46.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_47 : List Endpoint := [
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨104232,1,105588,636276551,6026⟩,
  ⟨99662,1,99662,600566475,6026⟩,
  ⟨129017,1,129017,777457069,6026⟩,
  ⟨124447,1,124447,749918249,6026⟩,
  ⟨66280498786231,132561000,500000,500000,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨6320681123,13000,493929,493929,1⟩,
  ⟨189379,1,189930,472546711,2488⟩,
  ⟨181860,1,181860,452468551,2488⟩,
  ⟨195099,1,195099,4854068439,24880⟩,
  ⟨187580,1,187580,4666995719,24880⟩,
  ⟨211426,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨211165,1,211165,211165,1⟩,
  ⟨207753,1,207753,207753,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨215316,1,215375,215375,1⟩,
  ⟨211721,1,211721,211721,1⟩,
  ⟨215001,1,215001,215001,1⟩,
  ⟨211406,1,211406,211406,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_47_pass : all_endpoint_checks_47.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_48 : List Endpoint := [
  ⟨211599,1,211599,211599,1⟩,
  ⟨209986,1,209986,209986,1⟩,
  ⟨208506,1,208506,208506,1⟩,
  ⟨206893,1,207116,207116,1⟩,
  ⟨49653,1,49653,49653,1⟩,
  ⟨58157,1,58157,58157,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194487,1,194487,1210881273,6226⟩,
  ⟨178341,1,178341,1110356277,6226⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨48920,1,48920,48920,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨104232,1,105588,636276551,6026⟩,
  ⟨99662,1,99662,600566475,6026⟩,
  ⟨129016,1,129017,777457069,6026⟩,
  ⟨124446,1,124447,749918249,6026⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨1338999999773,2678000,500000,500000,1⟩,
  ⟨813994975,1648,493929,493929,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_48_pass : all_endpoint_checks_48.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_49 : List Endpoint := [
  ⟨181257,1,181860,68379373,376⟩,
  ⟨173485,1,173485,65230373,376⟩,
  ⟨187579,1,187579,17632517,94⟩,
  ⟨179807,1,179807,16901949,94⟩,
  ⟨209958,1,209986,209986,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨209697,1,209697,209697,1⟩,
  ⟨207753,1,207753,207753,1⟩,
  ⟨0,1,0,0,1⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨58157,1,58157,58157,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨181137,1,181854,1145322143,6298⟩,
  ⟨171940,1,171940,1082883771,6298⟩,
  ⟨187573,1,187575,2362697301,12596⟩,
  ⟨178376,1,178378,2246851889,12596⟩,
  ⟨58157,1,58157,58157,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨179594,1,179594,179594,1⟩,
  ⟨177103,1,177103,177103,1⟩,
  ⟨179578,1,179578,179578,1⟩,
  ⟨177087,1,177192,177192,1⟩,
  ⟨114006,1,114006,114006,1⟩,
  ⟨115997,1,115997,115997,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨58157,1,58157,58157,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨114006,1,114006,114006,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_49_pass : all_endpoint_checks_49.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_50 : List Endpoint := [
  ⟨115997,1,115997,115997,1⟩,
  ⟨99661,1,99661,301277769,3023⟩,
  ⟨92733,1,92733,280334425,3023⟩,
  ⟨124445,1,124446,1504808653,12092⟩,
  ⟨117517,1,119236,1441809333,12092⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨1338999999773,2678000,500000,500000,1⟩,
  ⟨813994975,1648,493929,493929,1⟩,
  ⟨188737,1,189891,472449913,2488⟩,
  ⟨173446,1,173446,431534753,2488⟩,
  ⟨195059,1,195063,2426584491,12440⟩,
  ⟨179768,1,179772,2236364451,12440⟩,
  ⟨16334,1,16334,16334,1⟩,
  ⟨23598,1,23598,23598,1⟩,
  ⟨49653,1,49653,49653,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩,
  ⟨105647,1,252279,659207615,2613⟩,
  ⟨112483,1,112483,293920667,2613⟩,
  ⟨133032,1,259464,677979635,2613⟩,
  ⟨139868,1,140263,366507422,2613⟩,
  ⟨344247997025,688496,500000,500000,1⟩,
  ⟨7689315,16,500000,500000,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_50_pass : all_endpoint_checks_50.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_51 : List Endpoint := [
  ⟨485900,1,485900,485900,1⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨188047,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨194483,1,194487,1210881273,6226⟩,
  ⟨178337,1,178341,1110356277,6226⟩,
  ⟨527999987629,1056000,500000,500000,1⟩,
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨206845,1,208868,2517286513,12052⟩,
  ⟨191906,1,191906,2312860489,12052⟩,
  ⟨216261,1,216269,5212949899,24104⟩,
  ⟨201322,1,201330,4852860243,24104⟩,
  ⟨181225,1,220507,220507,1⟩,
  ⟨196301,1,214850,214850,1⟩,
  ⟨192938,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174782,1,174837,1003918303,5742⟩,
  ⟨114732,1,114787,659111203,5742⟩,
  ⟨231988,1,235845,235845,1⟩,
  ⟨227088,1,227088,227088,1⟩,
  ⟨220275,1,220275,220275,1⟩,
  ⟨215375,1,215375,215375,1⟩,
  ⟨219488,1,220275,220275,1⟩,
  ⟨216117,1,216117,216117,1⟩,
  ⟨215375,1,215375,215375,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_51_pass : all_endpoint_checks_51.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_52 : List Endpoint := [
  ⟨212004,1,212004,212004,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩,
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨527999987629,1056000,500000,500000,1⟩,
  ⟨650931581711,1320000,493130,493130,1⟩,
  ⟨500000,1,500000,500000,1⟩,
  ⟨641142461711,1320000,486013,486013,1⟩,
  ⟨233170,1,247873,647693840,2613⟩,
  ⟨93374,1,93374,243987953,2613⟩,
  ⟨251998,1,252279,659207615,2613⟩,
  ⟨112202,1,112483,293920667,2613⟩,
  ⟨189489,1,191902,59489763,310⟩,
  ⟨173432,1,173432,53764063,310⟩,
  ⟨201318,1,201327,624113773,3100⟩,
  ⟨185261,1,185270,574337073,3100⟩,
  ⟨218313,1,220507,220507,1⟩,
  ⟨214850,1,214850,214850,1⟩,
  ⟨211477,1,211477,211477,1⟩,
  ⟨208014,1,208014,208014,1⟩,
  ⟨155954,1,164883,631174177,3828⟩,
  ⟨95904,1,95904,367122565,3828⟩,
  ⟨174782,1,174837,1003918303,5742⟩,
  ⟨114732,1,114787,659111203,5742⟩,
  ⟨450471,4,216117,216117,1⟩,
  ⟨435731,4,211645,211645,1⟩,
  ⟨212004,1,212004,212004,1⟩,
  ⟨208319,1,208319,208319,1⟩,
  ⟨47155,1,47155,47155,1⟩,
  ⟨65258,1,65258,65258,1⟩,
  ⟨186977,1,189274,2356849771,12452⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_52_pass : all_endpoint_checks_52.all endpointChecked = true := by decide +kernel

def all_endpoint_checks_53 : List Endpoint := [
  ⟨171901,1,171901,2140521175,12452⟩,
  ⟨199020,1,199028,619575285,3113⟩,
  ⟨183944,1,183952,572643697,3113⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨127851,1,127851,127851,1⟩,
  ⟨50372,1,50372,50372,1⟩,
  ⟨66421,1,66421,66421,1⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem all_endpoint_checks_53_pass : all_endpoint_checks_53.all endpointChecked = true := by decide +kernel

def exactEndpointsBlocks : List (List Endpoint) := [all_endpoint_checks_0,all_endpoint_checks_1,all_endpoint_checks_2,all_endpoint_checks_3,all_endpoint_checks_4,all_endpoint_checks_5,all_endpoint_checks_6,all_endpoint_checks_7,all_endpoint_checks_8,all_endpoint_checks_9,all_endpoint_checks_10,all_endpoint_checks_11,all_endpoint_checks_12,all_endpoint_checks_13,all_endpoint_checks_14,all_endpoint_checks_15,all_endpoint_checks_16,all_endpoint_checks_17,all_endpoint_checks_18,all_endpoint_checks_19,all_endpoint_checks_20,all_endpoint_checks_21,all_endpoint_checks_22,all_endpoint_checks_23,all_endpoint_checks_24,all_endpoint_checks_25,all_endpoint_checks_26,all_endpoint_checks_27,all_endpoint_checks_28,all_endpoint_checks_29,all_endpoint_checks_30,all_endpoint_checks_31,all_endpoint_checks_32,all_endpoint_checks_33,all_endpoint_checks_34,all_endpoint_checks_35,all_endpoint_checks_36,all_endpoint_checks_37,all_endpoint_checks_38,all_endpoint_checks_39,all_endpoint_checks_40,all_endpoint_checks_41,all_endpoint_checks_42,all_endpoint_checks_43,all_endpoint_checks_44,all_endpoint_checks_45,all_endpoint_checks_46,all_endpoint_checks_47,all_endpoint_checks_48,all_endpoint_checks_49,all_endpoint_checks_50,all_endpoint_checks_51,all_endpoint_checks_52,all_endpoint_checks_53]

def exactEndpoints : List Endpoint := exactEndpointsBlocks.flatten

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem all_endpoint_checksBlocks : exactEndpointsBlocks.all (fun b=>b.all endpointChecked) = true := by
  simp only [exactEndpointsBlocks, List.all_cons, List.all_nil,all_endpoint_checks_0_pass,all_endpoint_checks_1_pass,all_endpoint_checks_2_pass,all_endpoint_checks_3_pass,all_endpoint_checks_4_pass,all_endpoint_checks_5_pass,all_endpoint_checks_6_pass,all_endpoint_checks_7_pass,all_endpoint_checks_8_pass,all_endpoint_checks_9_pass,all_endpoint_checks_10_pass,all_endpoint_checks_11_pass,all_endpoint_checks_12_pass,all_endpoint_checks_13_pass,all_endpoint_checks_14_pass,all_endpoint_checks_15_pass,all_endpoint_checks_16_pass,all_endpoint_checks_17_pass,all_endpoint_checks_18_pass,all_endpoint_checks_19_pass,all_endpoint_checks_20_pass,all_endpoint_checks_21_pass,all_endpoint_checks_22_pass,all_endpoint_checks_23_pass,all_endpoint_checks_24_pass,all_endpoint_checks_25_pass,all_endpoint_checks_26_pass,all_endpoint_checks_27_pass,all_endpoint_checks_28_pass,all_endpoint_checks_29_pass,all_endpoint_checks_30_pass,all_endpoint_checks_31_pass,all_endpoint_checks_32_pass,all_endpoint_checks_33_pass,all_endpoint_checks_34_pass,all_endpoint_checks_35_pass,all_endpoint_checks_36_pass,all_endpoint_checks_37_pass,all_endpoint_checks_38_pass,all_endpoint_checks_39_pass,all_endpoint_checks_40_pass,all_endpoint_checks_41_pass,all_endpoint_checks_42_pass,all_endpoint_checks_43_pass,all_endpoint_checks_44_pass,all_endpoint_checks_45_pass,all_endpoint_checks_46_pass,all_endpoint_checks_47_pass,all_endpoint_checks_48_pass,all_endpoint_checks_49_pass,all_endpoint_checks_50_pass,all_endpoint_checks_51_pass,all_endpoint_checks_52_pass,all_endpoint_checks_53_pass, Bool.and_self]

theorem all_endpoint_checks : exactEndpoints.all endpointChecked = true := valid_flatten all_endpoint_checksBlocks


theorem endpoint_count : exactEndpoints.length=1705 := by decide +kernel
theorem gate_count : exactGates.length=147 := by decide +kernel

theorem every_endpoint_real (r : Endpoint) (h : r∈exactEndpoints) :
    (r.affineNum:ℝ)/(r.affineDen:ℝ)≤(r.boundNum:ℝ)/(r.boundDen:ℝ) :=
  let P := endpoint_sound r (List.all_eq_true.mp all_endpoint_checks r h)
  P.1.trans P.2

theorem every_gate_reflects (g : Gate) (h : g∈exactGates) :
    0≤g.num ∧ 0<g.den ∧ g.tick≤500000 ∧
      ((g.tick=500000 ∧ g.num=0) ∨
        (g.tick≠500000 ∧ g.num*lowerPolyDen≤g.den*lowerPolyNum g.tick)) := by
  have A := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_gate_checks g h)
  obtain ⟨n,d,k⟩ := (of_decide_eq_true A.1 : 0≤g.num ∧ 0<g.den ∧ g.tick≤500000)
  refine ⟨n,d,k,?_⟩
  by_cases z : g.tick=500000
  · exact Or.inl ⟨z,of_decide_eq_true (by simpa only [if_pos z] using A.2)⟩
  · exact Or.inr ⟨z,of_decide_eq_true (by simpa only [if_neg z] using A.2)⟩

end A023393ExactArcEndpoints

#print axioms A023393ExactArcEndpoints.all_endpoint_checks
#print axioms A023393ExactArcEndpoints.all_gate_checks
#print axioms A023393ExactArcEndpoints.endpoint_count
#print axioms A023393ExactArcEndpoints.gate_count
#print axioms A023393ExactArcEndpoints.every_endpoint_real
#print axioms A023393ExactArcEndpoints.every_gate_reflects

namespace A023393GateToArcAngle
open A023393ExactArcEndpoints
open A023393LiteralRealGateBridge
open A023393SignedClosureFixture

theorem new_goodGate (g : Gate) (h : g∈exactGates) :
    A023393FourRaySexticFixture.goodGate g.num g.den g.tick=true :=
  List.all_eq_true.mp all_gate_checks g h

theorem contact_angle_tick_bound {g : Gate} (h : g∈exactGates) {z : ℝ}
    (hs : max 0 z≤(g.num:ℝ)/(g.den:ℝ)) :
    scale oneTick (Int.ofNat g.tick)≤Real.arccos (max 0 z) := by
  have hcos := hs.trans (gate_scaled_cosine (new_goodGate g h))
  have H := every_gate_reflects g h
  have r := tick_range H.2.2.1
  have Y := Real.arccos_le_arccos hcos
  rwa [Real.arccos_cos r.1 r.2] at Y

theorem contact_endpoint_angle_bound {e : Endpoint} {g : Gate} {z : ℝ}
    (he : e∈exactEndpoints) (hg : g∈exactGates)
    (jump : (e.boundNum:ℝ)/(e.boundDen:ℝ)≤(g.tick:ℝ))
    (hz : max 0 z≤(g.num:ℝ)/(g.den:ℝ)) :
    ((e.affineNum:ℝ)/(e.affineDen:ℝ))*oneTick≤Real.arccos (max 0 z) := by
  have H := (every_endpoint_real e he).trans jump
  have X := mul_le_mul_of_nonneg_right H oneTick_pos.le
  change _≤(g.tick:ℝ)*oneTick at X
  have C := contact_angle_tick_bound hg hz
  have M : ((Int.ofNat g.tick:Int):ℝ)=(g.tick:ℝ) := Int.cast_natCast _
  unfold scale at C
  rw [M] at C
  exact X.trans C

end A023393GateToArcAngle
#print axioms A023393GateToArcAngle.new_goodGate
#print axioms A023393GateToArcAngle.contact_angle_tick_bound
#print axioms A023393GateToArcAngle.contact_endpoint_angle_bound
