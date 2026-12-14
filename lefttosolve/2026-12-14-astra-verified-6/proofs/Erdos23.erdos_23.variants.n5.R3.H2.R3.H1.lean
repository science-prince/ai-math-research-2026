import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two exceptional vertices over a 23-vertex pentagon blow-up

Credit: @science-prince

The five edge products and the five smaller-side masses are monotone
coordinatewise. Thus a single edge can certify a whole box of choices:
use upper endpoints for masses and lower endpoints for the two products
on the right. First exchange the two exceptional rows, if necessary,
so the largest mass of the first dominates that of the second. This
bounds every mass of the second row even before we subdivide its box.

The five class sizes are handled up to rotation and reflection. The
checker only bisects boxes and tests inequalities. Fuel limits how many
bisections it may make, never grants success, and all checks run by
kernel reduction. The soundness proof works for arbitrary fuel.
-/

namespace PentCut

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def zeros : Row := ⟨0, 0, 0, 0, 0⟩

def edges (x : Row) : Row :=
  ⟨x.a*x.b, x.b*x.c, x.c*x.d, x.d*x.e, x.e*x.a⟩

def mass (x : Row) : Row :=
  ⟨min (x.a+x.b+x.d) (x.c+x.e), min (x.b+x.c+x.e) (x.d+x.a),
   min (x.c+x.d+x.a) (x.e+x.b), min (x.d+x.e+x.b) (x.a+x.c),
   min (x.e+x.a+x.c) (x.b+x.d)⟩

def covers (z l h v w : Row) : Bool :=
  Nat.ble (z.a+h.a+w.a) (25+max l.a v.a) ||
  Nat.ble (z.b+h.b+w.b) (25+max l.b v.b) ||
  Nat.ble (z.c+h.c+w.c) (25+max l.c v.c) ||
  Nat.ble (z.d+h.d+w.d) (25+max l.d v.d) ||
  Nat.ble (z.e+h.e+w.e) (25+max l.e v.e)

def width (l h : Row) : Nat :=
  max (max (h.a-l.a) (h.b-l.b)) (max (h.c-l.c) (max (h.d-l.d) (h.e-l.e)))

/-- Bisect a longest interval of the box. Soundness needs only the partition. -/
def fork (l h : Row) (f : Row → Row → Bool) : Bool :=
  let r := width l h
  if Nat.beq (h.a-l.a) r then
    let j := (l.a+h.a)/2
    f l {h with a:=j} && f {l with a:=j+1} h
  else if Nat.beq (h.b-l.b) r then
    let j := (l.b+h.b)/2
    f l {h with b:=j} && f {l with b:=j+1} h
  else if Nat.beq (h.c-l.c) r then
    let j := (l.c+h.c)/2
    f l {h with c:=j} && f {l with c:=j+1} h
  else if Nat.beq (h.d-l.d) r then
    let j := (l.d+h.d)/2
    f l {h with d:=j} && f {l with d:=j+1} h
  else
    let j := (l.e+h.e)/2
    f l {h with e:=j} && f {l with e:=j+1} h

def peak (x : Row) : Nat := max (max x.a x.b) (max x.c (max x.d x.e))

def cap (s : Nat) (x : Row) : Row :=
  ⟨min s x.a, min s x.b, min s x.c, min s x.d, min s x.e⟩

def cut (z l h v w : Row) : Bool :=
  let r := mass h
  covers z (edges l) r (edges v) (cap (peak r) (mass w))

/-- Try one edge for the whole box, then split the first nonsingleton row. -/
def check (z : Row) (n : Nat) : Row → Row → Row → Row → Bool :=
  Nat.rec (motive := fun _ => Row → Row → Row → Row → Bool)
    (fun l h v w => cut z l h v w)
    (fun _ step l h v w =>
      cut z l h v w ||
      (if Nat.beq (width l h) 0 then
         fork v w (fun i j => step l h i j)
       else fork l h (fun i j => step i j v w))) n

def verify (x : Row) : Bool := check (edges x) 30 zeros x zeros x

def below (x y : Row) : Prop :=
  x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d ∧ x.e ≤ y.e

theorem below_edges {x y : Row} (h : below x y) : below (edges x) (edges y) := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨Nat.mul_le_mul a b, Nat.mul_le_mul b c, Nat.mul_le_mul c d,
         Nat.mul_le_mul d e, Nat.mul_le_mul e a⟩

theorem below_mass {x y : Row} (h : below x y) : below (mass x) (mass y) := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [below, mass]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem below_peak {x y : Row} (h : below x y) : peak x ≤ peak y := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold peak
  omega

theorem below_cap {x y : Row} {s : Nat} (h : below x y) (hp : peak x ≤ s) :
    below x (cap s y) := by
  obtain ⟨a,b,c,d,e⟩ := h
  unfold peak at hp
  simp only [below, cap]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem covers_mono {z l h v w l' h' v' w' : Row} (hl : below l l') (hh : below h' h)
    (hv : below v v') (hw : below w' w) (hc : covers z l h v w = true) :
    covers z l' h' v' w' = true := by
  obtain ⟨a,b,c,d,e⟩ := hl
  obtain ⟨f,g,i,j,k⟩ := hh
  obtain ⟨m,n,o,p,q⟩ := hv
  obtain ⟨r,s,t,u,x⟩ := hw
  simp only [covers, Bool.or_eq_true, Nat.ble_eq] at hc ⊢
  rcases hc with (((h1|h2)|h3)|h4)|h5
  · exact .inl (.inl (.inl (.inl (by omega))))
  · exact .inl (.inl (.inl (.inr (by omega))))
  · exact .inl (.inl (.inr (by omega)))
  · exact .inl (.inr (by omega))
  · exact .inr (by omega)

theorem cut_sound {z l h v w t u : Row} (hl : below l t) (hh : below t h)
    (hv : below v u) (hw : below u w) (hp : peak (mass u) ≤ peak (mass t))
    (hc : cut z l h v w = true) :
    covers z (edges t) (mass t) (edges u) (mass u) = true :=
  covers_mono (below_edges hl) (below_mass hh) (below_edges hv)
    (below_cap (below_mass hw) (Nat.le_trans hp (below_peak (below_mass hh)))) hc

theorem fork_sound {l h x : Row} {f : Row → Row → Bool} (hl : below l x)
    (hh : below x h) (hf : fork l h f = true) :
    ∃ i j, below i x ∧ below x j ∧ f i j = true := by
  apply Classical.byContradiction
  intro hno
  have bad (i j : Row) (H : f i j = true) : ¬ (below i x ∧ below x j) :=
    fun w => hno ⟨i,j,w.1,w.2,H⟩
  simp only [fork] at hf
  repeat' split at hf
  all_goals
    obtain ⟨hf₁, hf₂⟩ := Bool.and_eq_true_iff.mp hf
    have h₁ := bad _ _ hf₁
    have h₂ := bad _ _ hf₂
    simp only [below] at h₁ h₂ hl hh
    omega

theorem check_sound {z t u : Row} (hp : peak (mass u) ≤ peak (mass t)) (n : Nat)
    {l h v w : Row} (hl : below l t) (hh : below t h) (hv : below v u) (hw : below u w)
    (hc : check z n l h v w = true) :
    covers z (edges t) (mass t) (edges u) (mass u) = true := by
  induction n generalizing l h v w with
  | zero => exact cut_sound hl hh hv hw hp hc
  | succ k ih =>
    change (cut z l h v w ||
      (if Nat.beq (width l h) 0 then
         fork v w (fun i j => check z k l h i j)
       else fork l h (fun i j => check z k i j v w))) = true at hc
    rcases Bool.or_eq_true_iff.mp hc with hcut | hstep
    · exact cut_sound hl hh hv hw hp hcut
    · split at hstep
      · obtain ⟨i,j,hi,hj,hij⟩ := fork_sound hv hw hstep
        exact ih hl hh hi hj hij
      · obtain ⟨i,j,hi,hj,hij⟩ := fork_sound hl hh hstep
        exact ih hi hj hv hw hij

theorem zero_below (x : Row) : below zeros x :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem covers_swap {z l h v w : Row} (hc : covers z v w l h = true) :
    covers z l h v w = true := by
  simp only [covers, Bool.or_eq_true, Nat.ble_eq] at hc ⊢
  rcases hc with (((h₁|h₂)|h₃)|h₄)|h₅
  · exact .inl (.inl (.inl (.inl (by omega))))
  · exact .inl (.inl (.inl (.inr (by omega))))
  · exact .inl (.inl (.inr (by omega)))
  · exact .inl (.inr (by omega))
  · exact .inr (by omega)

theorem verify_sound {a t u : Row} (ht : below t a) (hu : below u a) (hc : verify a = true) :
    covers (edges a) (edges t) (mass t) (edges u) (mass u) = true := by
  rcases Nat.le_total (peak (mass u)) (peak (mass t)) with h|h
  · exact check_sound h 30 (zero_below _) ht (zero_below _) hu hc
  · exact covers_swap (check_sound h 30 (zero_below _) hu (zero_below _) ht hc)

def upto (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun i prev => f (i+1) && prev) n

/-- Fix the first two class sizes. The third and fourth are a+k and a+j,
while the last is the remainder and must be at least b. -/
def group (a b : Nat) : Bool :=
  upto (23 - 3*a - 2*b) fun k =>
    upto (23 - 3*a - 2*b - k) fun j =>
      verify ⟨a, b, a+k, a+j, 23 - 3*a - b - k - j⟩

/-- Minimal class size a first, with the smaller of its two neighbours second. -/
def layer (a : Nat) : Bool :=
  upto ((23 - 5*a)/2) fun j => group a (a+j)

theorem upto_true {n : Nat} {f : Nat → Bool} (h : upto n f = true)
    (i : Nat) (hi : i ≤ n) : f i = true := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ k ih =>
    change (f (k+1) && upto k f) = true at h
    obtain ⟨ht,hp⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le hi with hl|he
    · exact ih hp i (by omega)
    · exact he.symm ▸ ht

def least (x : Row) : Prop := x.a ≤ x.b ∧ x.a ≤ x.c ∧ x.a ≤ x.d ∧ x.a ≤ x.e

def total (x : Row) : Nat := x.a+x.b+x.c+x.d+x.e

theorem canonical (layers : upto 4 layer = true) {x : Row} (h : least x) (ho : x.b ≤ x.e)
    (hs : total x = 23) : verify x = true := by
  obtain ⟨b,c,d,e⟩ := h
  unfold total at hs
  have h₀ := upto_true layers x.a (by omega)
  unfold layer at h₀
  have h₁ := upto_true h₀ (x.b-x.a) (by omega)
  rw [Nat.add_sub_of_le b] at h₁
  unfold group at h₁
  have h₂ := upto_true h₁ (x.c-x.a) (by omega)
  have h₃ := upto_true h₂ (x.d-x.a) (by omega)
  have he : 23 - 3*x.a - x.b - (x.c-x.a) - (x.d-x.a) = x.e := by omega
  rw [he, Nat.add_sub_of_le c, Nat.add_sub_of_le d] at h₃
  exact h₃

def turn (x : Row) : Row := ⟨x.b,x.c,x.d,x.e,x.a⟩

def flip (x : Row) : Row := ⟨x.a,x.e,x.d,x.c,x.b⟩

def good (x : Row) : Prop :=
  ∀ t u : Row, below t x → below u x →
    covers (edges x) (edges t) (mass t) (edges u) (mass u) = true

theorem turn_good {x : Row} (h : good (turn x)) : good x := by
  have shift {y : Row} (hy : below y x) : below (turn y) (turn x) := by
    obtain ⟨a,b,c,d,e⟩ := hy
    exact ⟨b,c,d,e,a⟩
  intro t u ht hu
  have hh := h (turn t) (turn u) (shift ht) (shift hu)
  simp only [covers, Bool.or_eq_true, Nat.ble_eq] at hh ⊢
  rcases hh with (((h₁|h₂)|h₃)|h₄)|h₅
  · exact .inl (.inl (.inl (.inr h₁)))
  · exact .inl (.inl (.inr h₂))
  · exact .inl (.inr h₃)
  · exact .inr h₄
  · exact .inl (.inl (.inl (.inl h₅)))

/-- Reflection reverses the edge order: a,b,c,d,e becomes e,d,c,b,a. -/
theorem flip_good {x : Row} (h : good (flip x)) : good x := by
  have mirror {y : Row} (hy : below y x) : below (flip y) (flip x) := by
    obtain ⟨a,b,c,d,e⟩ := hy
    exact ⟨a,e,d,c,b⟩
  intro t u ht hu
  have hh := h (flip t) (flip u) (mirror ht) (mirror hu)
  simp only [covers, Bool.or_eq_true, Nat.ble_eq, edges, mass, flip,
    Nat.mul_comm, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] at hh ⊢
  rcases hh with (((h₁|h₂)|h₃)|h₄)|h₅
  · exact .inr h₁
  · exact .inl (.inr h₂)
  · exact .inl (.inl (.inr h₃))
  · exact .inl (.inl (.inl (.inr h₄)))
  · exact .inl (.inl (.inl (.inl h₅)))

theorem least_good (layers : upto 4 layer = true) {x : Row} (h : least x) (hs : total x = 23) :
    good x := by
  rcases Nat.le_total x.b x.e with hb|he
  · exact fun _ _ ht hu => verify_sound ht hu (canonical layers h hb hs)
  · apply flip_good
    obtain ⟨b,c,d,e⟩ := h
    have h' : least (flip x) := ⟨e,d,c,b⟩
    have hs' : total (flip x) = 23 := by
      unfold total at hs
      simp only [total,flip]
      omega
    exact fun _ _ ht hu => verify_sound ht hu (canonical layers h' he hs')

theorem turn_total (x : Row) : total (turn x) = total x := by
  simp only [total,turn]
  omega

theorem all_good (layers : upto 4 layer = true) {x : Row} (hs : total x = 23) : good x := by
  have hm : least x ∨ least (turn x) ∨ least (turn (turn x)) ∨
      least (turn (turn (turn x))) ∨ least (turn (turn (turn (turn x)))) := by
    simp only [least,turn]
    omega
  rcases hm with h|h|h|h|h
  · exact least_good layers h hs
  · exact turn_good (least_good layers h (by simpa only [turn_total] using hs))
  · exact turn_good (turn_good (least_good layers h (by simpa only [turn_total] using hs)))
  · exact turn_good (turn_good (turn_good (least_good layers h
      (by simpa only [turn_total] using hs))))
  · exact turn_good (turn_good (turn_good (turn_good (least_good layers h
      (by simpa only [turn_total] using hs)))))

def values (a : Fin 5 → Nat) : Row := ⟨a 0, a 1, a 2, a 3, a 4⟩

theorem at_five (layers : upto 4 layer = true)
    (a t u : Fin 5 → Nat) (hs : a 0 + a 1 + a 2 + a 3 + a 4 = 23)
    (ht : ∀ i, t i ≤ a i) (hu : ∀ i, u i ≤ a i) :
    ∃ i : Fin 5, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
      min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
      ≤ 25 + max (t i*t (i+1)) (u i*u (i+1)) := by
  have h := all_good layers (x := values a) hs (values t) (values u)
    ⟨ht 0, ht 1, ht 2, ht 3, ht 4⟩ ⟨hu 0, hu 1, hu 2, hu 3, hu 4⟩
  simp only [covers, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (((h₀|h₁)|h₂)|h₃)|h₄
  · exact ⟨0,h₀⟩
  · exact ⟨1,h₁⟩
  · exact ⟨2,h₂⟩
  · exact ⟨3,h₃⟩
  · exact ⟨4,h₄⟩

/- The loop bounds are small enough to check the Boolean sweep by kernel reduction.
We split at the least class size to bound peak memory. -/
set_option maxHeartbeats 5000000 in
theorem sweep0 : layer 0 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sweep1 : layer 1 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sweep2 : layer 2 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sweep3 : layer 3 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem sweep4 : layer 4 = true := by decide +kernel

theorem layers : upto 4 layer = true := by
  have step (i : Nat) (f : Nat → Bool) (h : f (i+1) = true) (hp : upto i f = true) :
      upto (i+1) f = true := Bool.and_eq_true_iff.mpr ⟨h,hp⟩
  exact step 3 layer sweep4 (step 2 layer sweep3 (step 1 layer sweep2 (step 0 layer sweep1 sweep0)))

end PentCut

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3.H1 := by
  intro a t u hs ht hu
  rw [Fin.sum_univ_five] at hs
  exact PentCut.at_five PentCut.layers a t u hs ht hu
