import Lean
namespace MidsquareSlice

def GE : Option Int → Int → Prop
  | none, _ => True
  | some a, b => b ≤ a

def C (k : Int) (x y : Option Int) : Prop :=
  (∃ a : Int, x = some a ∧ a ≤ -k ∧ GE y (a+k)) ∨
  (∃ a : Int, y = some a ∧ a ≤ -k ∧ GE x (a+k))

structure LocalOps (F : Type) [Zero F] [Mul F] [Add F] where
  v : F → Option Int
  vzero : v 0 = none
  power : Int → F
  vpower : ∀ t, v (power t) = some t
  vmul : ∀ {m x μ}, v m = some μ → v (m*x) = (v x).map (fun t => μ+t)
  fromDifferent : ∀ {a b t}, v a = some t → GE (v b) (t+1) → v (a+b) = some t
  offsetByOutputHigh : ∀ {a b t}, v a = some t → GE (v (a+b)) (t+1) → v b = some t
  offsetByInputHigh : ∀ {a b t}, GE (v a) (t+1) → v (a+b) = some t → v b = some t
  xzero : ∀ m b : F, m*0+b = b
  mzero : ∀ x b : F, 0*x+b = b
  xcancel : ∀ {m b μ β}, v m = some μ → v b = some β →
    ∃ x : F, v x = some (β-μ) ∧ m*x+b = 0

theorem ge_mono {v : Option Int} {r s : Int} (h : GE v r) (hrs : s ≤ r) :
    GE v s := by
  cases v with
  | none => trivial
  | some t =>
    simp [GE] at h ⊢
    omega

theorem ge_shift {v : Option Int} {r μ : Int} (h : GE v r) :
    GE (v.map (fun t => μ+t)) (μ+r) := by
  cases v with
  | none => trivial
  | some t =>
    simp [GE] at h ⊢
    omega

variable {F : Type} [Zero F] [Mul F] [Add F] (V : LocalOps F)

theorem horizontal (k : Int) (b : F) : ∃ x : F, C k (V.v x) (V.v (0*x+b)) := by
  rcases h : V.v b with _ | β
  · refine ⟨V.power (-k), Or.inl ⟨-k, V.vpower _, by omega, ?_⟩⟩
    rw [V.mzero, h]
    trivial
  · let a := min (-k) (β-k)
    refine ⟨V.power a, Or.inl ⟨a, V.vpower _, ?_, ?_⟩⟩
    · dsimp [a]
      omega
    · rw [V.mzero, h]
      simp [GE, a]
      omega

theorem vertical (k : Int) (b : F) : ∃ y : F, C k (V.v b) (V.v y) := by
  rcases h : V.v b with _ | β
  · refine ⟨V.power (-k), Or.inr ⟨-k, V.vpower _, by omega, ?_⟩⟩
    trivial
  · let a := min (-k) (β-k)
    refine ⟨V.power a, Or.inr ⟨a, V.vpower _, ?_, ?_⟩⟩
    · dsimp [a]
      omega
    · simp [GE, a]
      omega

theorem steep {k μ : Int} {m b : F} (hm : V.v m = some μ) (h : k ≤ μ ∨ μ ≤ -k) :
    ∃ x : F, C k (V.v x) (V.v (m*x+b)) := by
  have pick : ∃ a : Int, a ≤ -k ∧ μ+a ≤ -k ∧ GE (V.v b) (μ+a+1) := by
    rcases hb : V.v b with _ | β
    · refine ⟨min (-k) (-k-μ), by omega, by omega, ?_⟩
      trivial
    · refine ⟨min (min (-k) (-k-μ)) (β-μ-1), by omega, by omega, ?_⟩
      simp [GE]
      omega
  obtain ⟨a, ha, hma, hb⟩ := pick
  let x := V.power a
  have hx : V.v x = some a := V.vpower a
  have hmx : V.v (m*x) = some (μ+a) := by rw [V.vmul hm, hx]; rfl
  have hy : V.v (m*x+b) = some (μ+a) := V.fromDifferent hmx hb
  rcases h with h | h
  · exact ⟨x, Or.inl ⟨a, hx, ha, by rw [hy]; simp [GE]; omega⟩⟩
  · exact ⟨x, Or.inr ⟨μ+a, hy, hma, by rw [hx]; simp [GE]; omega⟩⟩

theorem moderate {k μ : Int} {m b : F} (hm : V.v m = some μ) (hlo : -k < μ) (hhi : μ < k) :
    (∃ x : F, C k (V.v x) (V.v (m*x+b))) ↔
      ∃ β : Int, V.v b = some β ∧ β ≤ -k + max 0 μ := by
  constructor
  · rintro ⟨x, hh⟩
    rcases hh with ⟨a, hx, ha, hy⟩ | ⟨a, hy, ha, hx⟩
    · have hmx : V.v (m*x) = some (μ+a) := by rw [V.vmul hm, hx]; rfl
      have hgy : GE (V.v (m*x+b)) (μ+a+1) := ge_mono hy (by omega)
      exact ⟨μ+a, V.offsetByOutputHigh hmx hgy, by omega⟩
    · have hs := ge_shift (μ:=μ) hx
      have hgx : GE (V.v (m*x)) (a+1) := by
        rw [V.vmul hm]
        exact ge_mono hs (by omega)
      exact ⟨a, V.offsetByInputHigh hgx hy, by omega⟩
  · rintro ⟨β, hb, hβ⟩
    by_cases hβ0 : β ≤ -k
    · refine ⟨0, Or.inr ⟨β, ?_, hβ0, ?_⟩⟩
      · rw [V.xzero, hb]
      · rw [V.vzero]
        trivial
    · obtain ⟨x, hx, hy⟩ := V.xcancel hm hb
      refine ⟨x, Or.inl ⟨β-μ, hx, by omega, ?_⟩⟩
      rw [hy, V.vzero]
      trivial

theorem moderate_zero_intercept {k μ : Int} {m : F} (hm : V.v m = some μ)
    (hlo : -k < μ) (hhi : μ < k) : ¬ ∃ x : F, C k (V.v x) (V.v (m*x+0)) := by
  intro h
  obtain ⟨β, hβ, _⟩ := (moderate V hm hlo hhi).mp h
  rw [V.vzero] at hβ
  contradiction

#print axioms horizontal
#print axioms vertical
#print axioms steep
#print axioms moderate
#print axioms moderate_zero_intercept
end MidsquareSlice
