module

import Mathlib.Data.Real.Basic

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
