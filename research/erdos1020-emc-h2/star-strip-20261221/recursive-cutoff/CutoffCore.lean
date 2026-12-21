import Binomial

namespace E1020.BucketExact

def Gate (s l y : Nat) : Prop :=
  l*(s+1)*falling y l ≤ cap l s*falling (y-s) l

instance (s l y : Nat) : Decidable (Gate s l y) :=
  inferInstanceAs (Decidable (_ ≤ _))

theorem binomial_equiv (s l y : Nat) :
    Gate s l y ↔ l*(s+1)*binom y l ≤ cap l s*binom (y-s) l := by
  unfold Gate
  rw [falling_eq_fact_binom, falling_eq_fact_binom]
  rw [show l*(s+1)*(fact l*binom y l) = fact l*(l*(s+1)*binom y l) by ac_rfl,
      show cap l s*(fact l*binom (y-s) l) = fact l*(cap l s*binom (y-s) l) by ac_rfl]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left h (fact_pos l)
  · exact Nat.mul_le_mul_left _

theorem gateUp {s l y z : Nat} (hz : s+l ≤ z) (hzy : z ≤ y) (h : Gate s l z) :
    Gate s l y := by
  unfold Gate at *
  have hc : falling y l * falling (z-s) l ≤ falling z l * falling (y-s) l :=
    falling_cross y z s s l (fun j hj =>
      factor_cross (by omega) (by omega) (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hzy j)))
  apply Nat.le_of_mul_le_mul_right _ (falling_pos (z-s) l (by omega))
  calc
    (l*(s+1)*falling y l)*falling (z-s) l =
        l*(s+1)*(falling y l*falling (z-s) l) := by ac_rfl
    _ ≤ l*(s+1)*(falling z l*falling (y-s) l) := Nat.mul_le_mul_left _ hc
    _ = (l*(s+1)*falling z l)*falling (y-s) l := by ac_rfl
    _ ≤ (cap l s*falling (z-s) l)*falling (y-s) l := Nat.mul_le_mul_right _ h
    _ = (cap l s*falling (y-s) l)*falling (z-s) l := by ac_rfl

def baseN (s : Nat) : Nat := (5*s+4)/2

def low (s l T : Nat) : Nat := max (l*(s+1)) T

def StepOK (s l T y : Nat) : Prop :=
  low s l T ≤ y ∧ Gate s l y ∧ (y = low s l T ∨ ¬ Gate s l (y-1))

instance (s l T y : Nat) : Decidable (StepOK s l T y) := by
  unfold StepOK
  infer_instance

def RowOK (s : Nat) : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | l, T, y :: ys => StepOK s l T y ∧ RowOK s (l+1) (y+s+1) ys

def decRowOK (s : Nat) : (l T : Nat) → (ys : List Nat) → Decidable (RowOK s l T ys)
  | _, _, [] => isTrue trivial
  | l, T, y :: ys => by
    unfold RowOK
    letI := decRowOK s (l+1) (y+s+1) ys
    infer_instance

instance (s l T : Nat) (ys : List Nat) : Decidable (RowOK s l T ys) :=
  decRowOK s l T ys

theorem low_dom (s l T : Nat) (hl : 1 ≤ l) : s+l ≤ low s l T := by
  have h1 : s ≤ l*s := by
    simpa using Nat.mul_le_mul_right s hl
  have h2 : l*(s+1) ≤ low s l T := Nat.le_max_left ..
  rw [Nat.mul_succ] at h2
  omega

theorem smallest_step {s l T y z : Nat} (hl : 1 ≤ l)
    (hb : StepOK s l T y) (hz : low s l T ≤ z) (hg : Gate s l z) :
    y ≤ z := by
  obtain ⟨hy, _, hmin⟩ := hb
  by_cases hn : y ≤ z
  · exact hn
  exfalso
  have hs : s+l ≤ z := Nat.le_trans (low_dom s l T hl) hz
  rcases hmin with h | h
  · omega
  · exact h (gateUp hs (by omega) hg)

theorem row_sound (s : Nat) (Good : Nat → Nat → Prop)
    (step : ∀ z l, 2 ≤ l → l*(s+1) ≤ z →
      Good z l → l*(s+1)*binom z l ≤ cap l s*binom (z-s) l →
      Good (z+s+1) (l+1)) (ys : List Nat) :
    ∀ {l T}, 2 ≤ l → (∀ n, T ≤ n → Good n l) → RowOK s l T ys →
      ∀ {i y n}, ys[i]? = some y → y+s+1 ≤ n → Good n (l+i+1) := by
  induction ys with
  | nil =>
    intro l T hl hprior hc i y n hget hn
    simp at hget
  | cons y0 ys ih =>
    intro l T hl hprior hc i y n hget hn
    change StepOK s l T y0 ∧ RowOK s (l+1) (y0+s+1) ys at hc
    have next : ∀ n, y0+s+1 ≤ n → Good n (l+1) := by
      intro n hn
      let z := n-(s+1)
      have hyz : y0 ≤ z := by omega
      have hsum : z+s+1 = n := by omega
      have hd : s+l ≤ y0 := Nat.le_trans (low_dom s l T (by omega)) hc.1.1
      have hb : T ≤ y0 := Nat.le_trans (Nat.le_max_right ..) hc.1.1
      have hs : l*(s+1) ≤ y0 := Nat.le_trans (Nat.le_max_left ..) hc.1.1
      have hf : Gate s l z := gateUp hd hyz hc.1.2.1
      have hresult := step z l hl (Nat.le_trans hs hyz)
        (hprior z (Nat.le_trans hb hyz)) ((binomial_equiv s l z).1 hf)
      rwa [hsum] at hresult
    cases i with
    | zero =>
      have he : y0 = y := by simpa using hget
      subst y
      simpa using next n hn
    | succ i =>
      have hget' : ys[i]? = some y := by simpa using hget
      have hr := ih (l := l+1) (T := y0+s+1) (by omega) next hc.2 hget' hn
      have hk : l+1+i+1 = l+(i+1)+1 := by omega
      rw [hk] at hr
      exact hr

theorem row_star (s : Nat) (Good : Nat → Nat → Prop)
    (base : ∀ z, 5*s+3 ≤ 2*z → Good z 2)
    (step : ∀ z l, 2 ≤ l → l*(s+1) ≤ z →
      Good z l → l*(s+1)*binom z l ≤ cap l s*binom (z-s) l →
      Good (z+s+1) (l+1))
    {ys : List Nat} (hc : RowOK s 2 (baseN s) ys)
    {i y n : Nat} (hget : ys[i]? = some y) (hn : y+s+1 ≤ n) :
    Good n (2+i+1) := by
  apply row_sound s Good step ys (T := baseN s) (by decide) ?_ hc hget hn
  intro z hz
  apply base
  unfold baseN at hz
  omega

#print axioms gateUp
#print axioms smallest_step
#print axioms row_star

end E1020.BucketExact
