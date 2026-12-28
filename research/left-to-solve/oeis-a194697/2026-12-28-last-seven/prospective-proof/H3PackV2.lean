import OMAReductions.R_oeis_a194697_R1_H1_R1
import Mathlib

/- Narrow dyadic exterior branch closure. All A194443 left-copy geometry is credited to @thematthewdunlop-cpu; the A194697 top-two-row phase and Pascal argument is credited to @yxchen-leo. Full provenance is retained below. -/

section

namespace NarrowLastSeven

abbrev P := Int × Int
abbrev G := Nat → P → P → Prop

def height (p : P) : Int := p.1 + p.2
def ceiling (t : Nat) : Int := (3 * (t : Int) + 1) / 2
def active (p : P) : Prop :=
  p ≠ (0, 0) ∧ p.1 ≤ 2 * p.2 ∧ p.2 ≤ 2 * p.1
def touched (N : G) (t : Nat) (p : P) : Prop := ∃ u, N t p u
def single (N : G) (t : Nat) (p u : P) : Prop := ∀ w, N t p w ↔ w = u

def turn (u p q : P) : Prop :=
  let dx := p.1 - u.1
  let dy := p.2 - u.2
  let ex := q.1 - p.1
  let ey := q.2 - p.2
  if dx = 0 then ey = dy ∧ (ex = 1 ∨ ex = -1)
  else if dy = 0 then ex = dx ∧ (ey = 1 ∨ ey = -1)
  else (ex = dx ∧ ey = 0) ∨ (ex = 0 ∧ ey = dy)

def allowed (N : G) (t : Nat) (p q : P) : Prop :=
  ¬ N t p q ∧
  ¬ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ N t (p.1, q.2) (q.1, p.2))

def free (N : G) (t : Nat) (u p q : P) : Prop :=
  active p ∧ single N t p u ∧ turn u p q ∧ allowed N t p q

def clean (N : G) (t : Nat) : Prop :=
  ∀ u p q, free N t u p q → height p = ceiling t

def pascal : Nat → Int → Bool
  | 0, j => decide (j = 0)
  | n+1, j => (pascal n j != pascal n (j-1))

def evenTip (m j : Int) : P := (m + j, 2*m-j)
def south (p : P) : P := (p.1, p.2 - 1)
def west (p : P) : P := (p.1 - 1, p.2)
def oddTip (a j : Int) : P := (a+1+j, 2*a+1-j)

structure Flow (N : G) : Prop where
  edgeSym : ∀ t p q, N t p q → N t q p
  heightBound : ∀ t p u, N t p u → height p ≤ ceiling t
  incoming : ∀ t u p q, 1 ≤ t → free N (t+1) u p q → ∃ w, free N t w u p
  newborn : ∀ t u p q, 1 ≤ t → free N (t+1) u p q → ¬ touched N t p
  nextNear : ∀ t p v, 1 ≤ t → (N (t+1) p v ↔
    N t p v ∨ (∃ u, free N t u p v) ∨ (∃ u, free N t u v p))
  oddRow : ∀ (a : Nat) j u, N (2*a+1) (oddTip a j) u ↔
    pascal a j = true ∧ u = west (south (oddTip a j))
  evenRow : ∀ (a : Nat) j u, N (2*a+2) (evenTip (a+1) j) u ↔
    (pascal a j = true ∧ u = south (evenTip (a+1) j)) ∨
    (pascal a (j-1) = true ∧ u = west (evenTip (a+1) j))

theorem ceiling_even (a : Nat) : ceiling (2*a+2) = 3*((a:Int)+1) := by
  simp only [ceiling, Int.natCast_add, Int.natCast_mul]; omega

theorem ceiling_odd (a : Nat) : ceiling (2*a+1) = 3*(a:Int)+2 := by
  simp only [ceiling, Int.natCast_add, Int.natCast_mul]; omega

theorem top_even (m : Int) (p : P) (h : height p = 3*m) :
    p = evenTip m (p.1-m) := by
  rcases p with ⟨x,y⟩
  simp only [height] at h
  simp only [evenTip, Prod.mk.injEq]; omega

theorem top_odd (a : Int) (p : P) (h : height p = 3*a+2) :
    p = oddTip a (p.1-a-1) := by
  rcases p with ⟨x,y⟩
  simp only [height] at h
  simp only [oddTip, Prod.mk.injEq]; omega

theorem evenTip_active {m j : Int} (hp : 0 < m) :
    active (evenTip m j) ↔ 0 ≤ j ∧ j ≤ m := by
  simp only [active, evenTip, ne_eq, Prod.mk.injEq]; omega

theorem pascal_range (n : Nat) (j : Int) (h : pascal n j = true) :
    0 ≤ j ∧ j ≤ n := by
  induction n generalizing j with
  | zero =>
    simp only [pascal, decide_eq_true_eq] at h
    omega
  | succ n ih =>
    simp only [pascal, bne_iff_ne] at h
    cases x : pascal n j <;> cases y : pascal n (j-1) <;>
      rw [x,y] at h <;> simp at h
    · have z := ih _ y; omega
    · have z := ih _ x; omega

theorem pascal_double (n : Nat) (j : Int) :
    pascal (2*n) (2*j) = pascal n j ∧ pascal (2*n) (2*j+1) = false := by
  induction n generalizing j with
  | zero =>
    constructor
    · simp [pascal,show (2*j = 0) ↔ j = 0 by omega]
    · simp [pascal,show 2*j+1 ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih j
    obtain ⟨c,d⟩ := ih (j-1)
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [pascal]
    have e₁ : 2*j - 1 = 2*(j-1)+1 := by omega
    have e₂ : 2*j - 1 - 1 = 2*(j-1) := by omega
    simp [e₁,show 2*j+1-1=2*j by omega,a,b,c,d]

theorem pascal_double_succ (n : Nat) (j : Int) :
    pascal (2*n+1) (2*j) = pascal n j ∧
    pascal (2*n+1) (2*j+1) = pascal n j := by
  obtain ⟨a,b⟩ := pascal_double n j
  obtain ⟨_,c⟩ := pascal_double n (j-1)
  simp [pascal,show 2*j-1=2*(j-1)+1 by omega,show 2*j+1-1=2*j by omega,
    a,b,c]

theorem pascal_succ_pow (k : Nat) (j : Int) :
    pascal (2^k-1) j = true ↔ 0 ≤ j ∧ j < (2^k : Nat) := by
  induction k generalizing j with
  | zero => simp only [Nat.pow_zero, Nat.sub_self, pascal, decide_eq_true_eq]; omega
  | succ k ih =>
    have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show (2:Nat)^k*2-1 = 2*(2^k-1)+1 by omega]
    have ev : j=2*(j/2) ∨ j=2*(j/2)+1 := by omega
    obtain ⟨a,b⟩ := pascal_double_succ (2^k-1) (j/2)
    rcases ev with ev|ev
    · have eq : pascal (2*(2^k-1)+1) j = pascal (2^k-1) (j/2) :=
        (congrArg (pascal _) ev).trans a
      rw [eq, ih, Int.natCast_mul]
      omega
    · have eq : pascal (2*(2^k-1)+1) j = pascal (2^k-1) (j/2) :=
        (congrArg (pascal _) ev).trans b
      rw [eq, ih, Int.natCast_mul]
      omega


theorem lit_four (k : Nat) (j : Int) :
    pascal (4*(2^k-1)) j = true ↔ 0 ≤ j ∧ j ≤ (4*(2^k-1) : Nat) ∧ j%4=0 := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  rw [show 4*(2^k-1)=2*(2*(2^k-1)) by omega]
  obtain ⟨a,b⟩ := pascal_double (2*(2^k-1)) (j/2)
  obtain ⟨c,d⟩ := pascal_double (2^k-1) (j/4)
  have casej : j=4*(j/4) ∨ j=4*(j/4)+1 ∨ j=4*(j/4)+2 ∨ j=4*(j/4)+3 := by omega
  have cast : ((2*(2*(2^k-1)) : Nat) : Int) = 4*((((2:Nat)^k):Int)-1) := by omega
  rcases casej with e|e|e|e
  · have z : j/2 = 2*(j/4) := by omega
    have p : pascal (2*(2*(2^k-1))) j = pascal (2^k-1) (j/4) := by
      calc
        _ = pascal (2*(2*(2^k-1))) (2*(j/2)) := congrArg _ (by omega)
        _ = pascal (2*(2^k-1)) (2*(j/4)) := a.trans (congrArg _ z)
        _ = _ := c
    rw [p, pascal_succ_pow, cast]
    omega
  · have p : pascal (2*(2*(2^k-1))) j = false :=
      (congrArg (pascal _) (show j=2*(j/2)+1 by omega)).trans b
    rw [p]; simp; omega
  · have z : j/2 = 2*(j/4)+1 := by omega
    have p : pascal (2*(2*(2^k-1))) j = false := by
      calc
        _ = pascal (2*(2*(2^k-1))) (2*(j/2)) := congrArg _ (by omega)
        _ = pascal (2*(2^k-1)) (2*(j/4)+1) := a.trans (congrArg _ z)
        _ = _ := d
    rw [p]; simp; omega
  · have p : pascal (2*(2*(2^k-1))) j = false :=
      (congrArg (pascal _) (show j=2*(j/2)+1 by omega)).trans b
    rw [p]; simp; omega

theorem lit_01 (k : Nat) (j : Int) :
    pascal (4*(2^k-1)+1) j = true ↔
    0 ≤ j ∧ j ≤ (4*(2^k-1)+1 : Nat) ∧ (j%4=0 ∨ j%4=1) := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have pred : ((4*(2^k-1) : Nat) : Int) % 4 = 0 := by omega
  have h := lit_four k j
  have g := lit_four k (j-1)
  unfold pascal
  cases a : pascal (4*(2^k-1)) j <;> cases b : pascal (4*(2^k-1)) (j-1) <;>
    rw [a] at h <;> rw [b] at g <;> simp at h g ⊢ <;> omega

theorem lit_even (k : Nat) (j : Int) :
    pascal (2*(2^k-1)) j = true ↔
    0 ≤ j ∧ j ≤ (2*(2^k-1) : Nat) ∧ j%2=0 := by
  have pos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨a,b⟩ := pascal_double (2^k-1) (j/2)
  rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
  · have p : pascal (2*(2^k-1)) j = pascal (2^k-1) (j/2) :=
      (congrArg (pascal _) e).trans a
    rw [p, pascal_succ_pow]
    omega
  · have p : pascal (2*(2^k-1)) j = false := (congrArg (pascal _) e).trans b
    rw [p]; simp; omega


theorem branch_NE (p q : P) :
    turn (west (south p)) p q ↔
      (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2+1) := by
  have h₁ : p.1-(p.1-1)=1 := by omega
  have h₂ : p.2-(p.2-1)=1 := by omega
  simp only [turn,west,south,h₁,h₂,show (1:Int) ≠ 0 by decide,if_false]
  omega

theorem branch_S (p q : P) :
    turn (south p) p q ↔ q.2=p.2+1 ∧ (q.1=p.1-1 ∨ q.1=p.1+1) := by
  have h : p.2-(p.2-1)=1 := by omega
  simp only [turn,south,Int.sub_self,h,if_true]
  omega

theorem branch_W (p q : P) :
    turn (west p) p q ↔ q.1=p.1+1 ∧ (q.2=p.2-1 ∨ q.2=p.2+1) := by
  have h : p.1-(p.1-1)=1 := by omega
  simp only [turn,west,Int.sub_self,h,show (1:Int) ≠ 0 by decide,if_false,if_true]
  omega

theorem branch_SE (p q : P) :
    turn (p.1-1,p.2+1) p q ↔
      (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2-1) := by
  have h₁ : p.1-(p.1-1)=1 := by omega
  have h₂ : p.2-(p.2+1) = -1 := by omega
  simp only [turn,h₁,h₂,show (1:Int) ≠ 0 by decide,show (-1:Int) ≠ 0 by decide,if_false]
  omega

theorem branch_NW (p q : P) :
    turn (p.1+1,p.2-1) p q ↔
      (q.1=p.1-1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2+1) := by
  have h₁ : p.1-(p.1+1) = -1 := by omega
  have h₂ : p.2-(p.2-1)=1 := by omega
  simp only [turn,h₁,h₂,show (1:Int) ≠ 0 by decide,show (-1:Int) ≠ 0 by decide,if_false]
  omega

variable {N : G}

theorem touches {t : Nat} {u p q : P} (o : free N t u p q) : N t p u :=
  (o.2.1 u).mpr rfl

theorem top_even_turns (F : Flow N) {a : Nat} {j : Int} {u q : P}
    (g : free N (2*a+2) u (evenTip (a+1) j) q) :
    q = ((evenTip (a+1) j).1+1, (evenTip (a+1) j).2+1) ∨
    (pascal a j = true ∧ u = south (evenTip (a+1) j) ∧ q = evenTip (a+1) (j-1)) ∨
    (pascal a (j-1) = true ∧ u = west (evenTip (a+1) j) ∧ q = evenTip (a+1) (j+1)) := by
  have d := g.2.2.1
  rcases (F.evenRow a j u).mp (touches g) with ⟨l,rfl⟩|⟨l,rfl⟩
  · have d := (branch_S _ _).mp d
    simp only [evenTip] at d
    rcases d.2 with e|e
    · exact .inr (.inl ⟨l,rfl,Prod.ext (by simp only [evenTip]; omega) (by simp only [evenTip]; omega)⟩)
    · exact .inl (Prod.ext (by simpa [evenTip] using e) (by simpa [evenTip] using d.1))
  · have d := (branch_W _ _).mp d
    simp only [evenTip] at d
    rcases d.2 with e|e
    · exact .inr (.inr ⟨l,rfl,Prod.ext (by simp only [evenTip]; omega) (by simp only [evenTip]; omega)⟩)
    · exact .inl (Prod.ext (by simpa [evenTip] using d.1) (by simpa [evenTip] using e))

def axisMove (p q : P) : Prop :=
  ((q.1=p.1+1 ∨ q.1=p.1-1) ∧ q.2=p.2) ∨
  (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1))

def diagMove (p q : P) : Prop :=
  (q.1=p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)

structure PhaseRows (N : G) : Prop where
  flow : Flow N
  axis : ∀ a u p q, free N (2*a+1) u p q → axisMove p q
  diag : ∀ a u p q, free N (2*a+2) u p q → diagMove p q
  evenPaint : ∀ a u p q, free N (2*a+2) u p q → (height p - ceiling (2*a+2)) % 2=0
  oddPaint : ∀ a u p q, free N (2*a+1) u p q → (height p - ceiling (2*a+1)) % 2=0
  startGap : ∀ p, height p=1 → ¬touched N 1 p


end NarrowLastSeven


namespace NarrowLastSeven

def mirrorPoint (p : P) : P := (p.2,p.1)
def reflectInvariant (N : G) : Prop := ∀ t p q, N t p q → N t (mirrorPoint p) (mirrorPoint q)
def extremalBase (N : G) (h : Nat) : Prop :=
  ∀ u p q, free N (2*h) u p q → p.1=(h:Int) ∨ p.2=(h:Int)
def relativeRoom (h : Nat) (p : P) : Prop :=
  3*(h:Int) < height p ∧ 2*p.2-p.1 < 3*(h:Int) ∧ 2*p.1-p.2 < 3*(h:Int)

theorem relativeRoom_active {h : Nat} {p : P} (R : relativeRoom h p) : active p := by
  have z : 0 ≤ (h:Int) := Int.natCast_nonneg h
  rcases p with ⟨x,y⟩
  simp only [relativeRoom,height,active,ne_eq,Prod.mk.injEq] at *
  omega

theorem relativeRoom_empty_base {h : Nat} {p : P} (F : Flow N) (R : relativeRoom h p) :
    ¬touched N (2*h) p := by
  have cap : ceiling (2*h)=3*(h:Int) := by
    simp only [ceiling,Int.natCast_mul]
    omega
  intro tt
  obtain ⟨u,e⟩ := tt
  have b := F.heightBound _ _ _ e
  rw [cap] at b
  exact (Int.not_le.mpr R.1) b

theorem freshIncoming (F : Flow N) {t : Nat} {p u : P} (T : 1 ≤ t)
    (s : single N (t+1) p u) (fr : ¬touched N t p) :
    ∃ v, free N t v u p := by
  rcases (F.nextNear _ _ _ T).mp ((s u).mpr rfl) with old|⟨v,f⟩|b
  · exact False.elim (fr ⟨u,old⟩)
  · exact False.elim (fr ⟨v,touches f⟩)
  · exact b

theorem phaseUnit (F : PhaseRows N) {t : Nat} {u p q : P} (T : 1 ≤ t)
    (f : free N t u p q) : diagMove p q ∨ axisMove p q := by
  by_cases odd : t%2=1
  · have eq : t=2*(t/2)+1 := by omega
    exact .inr (F.axis _ _ _ _ (eq ▸ f))
  · have eq : t=2*(t/2-1)+2 := by omega
    exact .inl (F.diag _ _ _ _ (eq ▸ f))

theorem turn_propagates_unit {u p q : P} (M : diagMove u p ∨ axisMove u p)
    (T : turn u p q) : diagMove p q ∨ axisMove p q := by
  unfold turn at T
  dsimp at T
  unfold diagMove axisMove at M ⊢
  split at T
  · omega
  · split at T <;> omega

theorem axis_single_parent {t : Nat} {p u : P} (S : reflectInvariant N)
    (ax : p.1=p.2) (edge : single N t p u) : u.1=u.2 := by
  have eq : mirrorPoint p=p := Prod.ext ax.symm ax
  have g := S _ _ _ ((edge u).mpr rfl)
  rw [eq] at g
  exact (congrArg Prod.snd ((edge _).mp g))

theorem diag_offer_off_axis {t : Nat} {u p q : P} (S : reflectInvariant N)
    (E : single N t p u) (T : turn u p q) (D : diagMove p q) : p.1≠p.2 := by
  intro ax
  have a := axis_single_parent S ax E
  unfold turn at T
  dsimp at T
  unfold diagMove at D
  split at T
  · omega
  · split at T <;> omega

theorem free_reaches_cone (F : PhaseRows N) (h n : Nat) (H : 1 ≤ h) (B : extremalBase N h)
    {u p q : P} (freeMove : free N (2*h+n) u p q) :
    p.1 ≤ (h:Int)+n ∨ p.2 ≤ (h:Int)+n := by
  induction n generalizing u p q with
  | zero =>
    have e := B _ _ _ (by simpa using freeMove)
    omega
  | succ n ih =>
    have f : free N (2*h+n+1) u p q := by simpa [Nat.add_assoc] using freeMove
    obtain ⟨w,prev⟩ := F.flow.incoming (2*h+n) _ _ _ (by omega) f
    have e := ih prev
    have m := phaseUnit F (by omega) prev
    unfold diagMove axisMove at m
    omega

theorem fresh_head_reaches_cone (F : PhaseRows N) (h n : Nat) (H : 1 ≤ h)
    (B : extremalBase N h) {p u : P} (edge : single N (2*h+(n+1)) p u)
    (fresh : ¬touched N (2*h+n) p) :
    p.1 ≤ (h:Int)+(n+1) ∨ p.2 ≤ (h:Int)+(n+1) := by
  have e : single N (2*h+n+1) p u := by simpa [Nat.add_assoc] using edge
  obtain ⟨w,prev⟩ := freshIncoming F.flow (by omega) e fresh
  have a := free_reaches_cone F h n H B prev
  have m := phaseUnit F (by omega) prev
  unfold diagMove axisMove at m
  omega

theorem fresh_head_offer_guards (F : PhaseRows N) {h n : Nat} (H : 1 ≤ h)
    (B : extremalBase N h) (S : reflectInvariant N)
    {p u q : P} (edge : single N (2*h+(n+1)) p u) (fresh : ¬touched N (2*h+n) p)
    (T : turn u p q) :
      (p.1 ≤ (h:Int)+(n+1) ∨ p.2 ≤ (h:Int)+(n+1)) ∧
      (diagMove p q ∨ axisMove p q) ∧ (diagMove p q → p.1≠p.2) := by
  have e : single N (2*h+n+1) p u := by simpa [Nat.add_assoc] using edge
  obtain ⟨v,prev⟩ := freshIncoming F.flow (by omega) e fresh
  exact ⟨fresh_head_reaches_cone F h n H B edge fresh,
    turn_propagates_unit (phaseUnit F (by omega) prev) T,
    diag_offer_off_axis S edge T⟩


def onlyExtreme (N : G) (h : Nat) : Prop :=
  ∀ u p q, free N (2*h) u p q → p=((h:Int),2*(h:Int)) ∨ p=(2*(h:Int),(h:Int))

def occupiedRear (N : G) (h : Nat) : Prop :=
  ∀ p, active p → 3*(h:Int)-1 ≤ height p → height p ≤ 3*(h:Int) → touched N (2*h) p

theorem extremal_base_of_only {h : Nat} (b : onlyExtreme N h) : extremalBase N h := by
  intro u p q f
  rcases b u p q f with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

theorem active_first_beyond_rear {h : Nat} {u p q : P} (F : Flow N) (H : 1 ≤ h)
    (B : onlyExtreme N h) (f : free N (2*h) u p q) (a : active q) :
    3*(h:Int) < height q := by
  have kcast : (↑(h-1):Int)+1 = (h:Int) := by omega
  have eq : 2*h=2*(h-1)+2 := by omega
  rcases B _ _ _ f with lp|rp
  · have e : p=evenTip ((↑(h-1):Int)+1) 0 := by rw [lp,kcast]; simp [evenTip]
    rw [e,eq] at f
    rcases top_even_turns F f with rfl|⟨_,_,rfl⟩|⟨l,_,_⟩
    · simp only [evenTip,height]; omega
    · have b := (evenTip_active (m := (↑(h-1):Int)+1) (j := 0-1) (by omega)).mp a
      omega
    · have z := (pascal_range _ _ l).1
      omega
  · have e : p=evenTip ((↑(h-1):Int)+1) (h:Int) := by
      rw [rp,kcast]
      apply Prod.ext <;> simp [evenTip] <;> omega
    rw [e,eq] at f
    rcases top_even_turns F f with rfl|⟨l,_,_⟩|⟨_,_,rfl⟩
    · simp only [evenTip,height]; omega
    · have z := (pascal_range _ _ l).2
      omega
    · have b := (evenTip_active (m := (↑(h-1):Int)+1) (j := (h:Int)+1) (by omega)).mp a
      omega

theorem touched_stays (F : Flow N) (t n : Nat) {p : P} (T : 1 ≤ t)
    (start : touched N t p) : touched N (t+n) p := by
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨r,e⟩ := ih
    exact ⟨r,(F.nextNear (t+n) p r (by omega)).mpr (.inl e)⟩

theorem all_free_beyond_rear (F : PhaseRows N) (h n : Nat)
    (H : 1 ≤ h) (B : onlyExtreme N h) (R : occupiedRear N h)
    {u p q : P} (f : free N (2*h+(n+1)) u p q) : 3*(h:Int) < height p := by
  have ff : free N (2*h+n+1) u p q := by simpa [Nat.add_assoc] using f
  obtain ⟨v,prev⟩ := F.flow.incoming (2*h+n) _ _ _ (by omega) ff
  cases n with
  | zero => exact active_first_beyond_rear F.flow H B prev ff.1
  | succ n =>
    have old := all_free_beyond_rear F h n H B R prev
    have M := phaseUnit F (by omega) prev
    have low : 3*(h:Int)-1 ≤ height p := by
      unfold diagMove axisMove at M
      unfold height at old ⊢
      omega
    by_cases hit : 3*(h:Int) < height p
    · exact hit
    · have I := R _ ff.1 low (Int.le_of_not_gt hit)
      have T := touched_stays F.flow (2*h) (n+1) (by omega) I
      exact False.elim (F.flow.newborn _ _ _ _ (by omega) ff T)
termination_by n

theorem no_even_axis_single (F : PhaseRows N) (S : reflectInvariant N)
    {t : Nat} {u p q : P} (T : 1 ≤ t) (odd : t%2=1)
    (f : free N (t+1) u p q) : p.1≠p.2 := by
  intro onAxis
  have parent := axis_single_parent S onAxis f.2.1
  obtain ⟨v,prev⟩ := F.flow.incoming t _ _ _ T f
  have eq : t=2*(t/2)+1 := by omega
  have a := F.axis _ _ _ _ (eq ▸ prev)
  unfold axisMove at a
  omega


theorem first_cap_branch_outside {h : Nat} {u p q : P} (F : Flow N) (H : 1 ≤ h)
    (B : onlyExtreme N h) (f : free N (2*h) u p q) (cap : height q=3*(h:Int)) :
    q.1 < (h:Int) ∨ q.2 < (h:Int) := by
  have kcast : (↑(h-1):Int)+1 = (h:Int) := by omega
  have eq : 2*h=2*(h-1)+2 := by omega
  rcases B _ _ _ f with lp|rp
  · have e : p=evenTip ((↑(h-1):Int)+1) 0 := by rw [lp,kcast]; simp [evenTip]
    rw [e,eq] at f
    rcases top_even_turns F f with rfl|⟨_,_,rfl⟩|⟨l,_,_⟩
    · simp only [evenTip,height] at cap; omega
    · left
      simp only [evenTip]; omega
    · have z := (pascal_range _ _ l).1
      omega
  · have e : p=evenTip ((↑(h-1):Int)+1) (h:Int) := by
      rw [rp,kcast]
      apply Prod.ext <;> simp [evenTip] <;> omega
    rw [e,eq] at f
    rcases top_even_turns F f with rfl|⟨l,_,_⟩|⟨_,_,rfl⟩
    · simp only [evenTip,height] at cap; omega
    · have z := (pascal_range _ _ l).2
      omega
    · right
      simp only [evenTip]; omega

def emptyCapEdges (N : G) (h : Nat) : Prop :=
  ∀ p q, height p=3*(h:Int) → height q=3*(h:Int) → ¬N (2*h) p q

theorem no_interior_cap_edge (F : PhaseRows N) (h n : Nat)
    (H : 1 ≤ h) (B : onlyExtreme N h) (R : occupiedRear N h) (C : emptyCapEdges N h)
    {p q : P} (pCap : height p=3*(h:Int)) (qCap : height q=3*(h:Int))
    (pX : (h:Int) ≤ p.1) (pY : (h:Int) ≤ p.2)
    (qX : (h:Int) ≤ q.1) (qY : (h:Int) ≤ q.2) :
    ¬N (2*h+n) p q := by
  induction n with
  | zero => exact C p q pCap qCap
  | succ n ih =>
    intro e
    have ee : N (2*h+n+1) p q := by simpa [Nat.add_assoc] using e
    rcases (F.flow.nextNear (2*h+n) p q (by omega)).mp ee with old|⟨u,out⟩|⟨u,out⟩
    · exact ih old
    · cases n with
      | zero =>
        have bad := first_cap_branch_outside F.flow H B out qCap
        omega
      | succ n =>
        have bad := all_free_beyond_rear F h n H B R out
        omega
    · cases n with
      | zero =>
        have bad := first_cap_branch_outside F.flow H B out pCap
        omega
      | succ n =>
        have bad := all_free_beyond_rear F h n H B R out
        omega



end NarrowLastSeven


namespace NarrowLastSeven

def shiftPoint (h : Nat) (p : P) : P := (p.1+h,p.2+h)
def shiftHistory (N : G) (h : Nat) : G := fun n p q =>
  N (2*h+n) (shiftPoint h p) (shiftPoint h q)
def roofPoint (h i : Nat) : P := ((i:Int),(h:Int)+((i:Int)+1)/2)
def onLeftRoof (h : Nat) (p : P) : Prop := p.2=(h:Int)+(p.1+1)/2

theorem pascal_pow_prefix (k m : Nat) (H : m < 2^k) :
    pascal ((2:Nat)^k+m) (m:Int)=true := by
  induction k generalizing m with
  | zero =>
    have e : m=0 := by simp at H; omega
    subst m
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at H ⊢
    let b := m/2
    have bsmall : b < 2^k := by omega
    have z := ih b bsmall
    rcases show m=2*b ∨ m=2*b+1 by omega with ev|od
    · have e₁ : 2^k*2 + m = 2*(2^k+b) := by omega
      have e₂ : (m:Int)=2*(b:Int) := by omega
      rw [e₁,e₂,(pascal_double _ _).1,z]
    · have e₁ : 2^k*2 + m = 2*(2^k+b)+1 := by omega
      have e₂ : (m:Int)=2*(b:Int)+1 := by omega
      rw [e₁,e₂,(pascal_double_succ _ _).2,z]

theorem edge_stays (F : Flow N) (t n : Nat) {p q : P} (T : 1 ≤ t)
    (start : N t p q) : N (t+n) p q := by
  induction n with
  | zero => exact start
  | succ n ih => exact (F.nextNear (t+n) p q (by omega)).mpr (.inl ih)

theorem edge_stays_le (F : Flow N) {t t' : Nat} {p q : P} (T : 1 ≤ t) (T' : t ≤ t')
    (start : N t p q) : N t' p q := by
  have e : t'=t+(t'-t) := by omega
  rw [e]
  exact edge_stays F t _ T start

theorem touched_at_roof_birth (F : Flow N) (k i : Nat) (I : i < 2*2^k) :
    let h := (2:Nat)^k
    shiftHistory N h (i+1) (roofPoint h i) (roofPoint h (i+1)) := by
  let h := (2:Nat)^k
  change N (2*h+(i+1)) (shiftPoint h (roofPoint h i)) (shiftPoint h (roofPoint h (i+1)))
  change i < 2*h at I
  let m := i/2
  have j : m < h := by omega
  have lit : pascal (h+m) (m:Int)=true := pascal_pow_prefix _ _ j
  rcases show i=2*m ∨ i=2*m+1 by omega with iv|iv
  · have t : 2*h+(i+1)=2*(h+m)+1 := by omega
    have p : shiftPoint h (roofPoint h i) = west (south (oddTip (↑(h+m)) (m:Int))) := by
      simp only [shiftPoint,roofPoint,west,south,oddTip,Prod.mk.injEq]
      omega
    have q : shiftPoint h (roofPoint h (i+1)) = oddTip (↑(h+m)) (m:Int) := by
      simp only [shiftPoint,roofPoint,oddTip,Prod.mk.injEq]
      omega
    rw [t,p,q]
    exact F.edgeSym _ _ _ ((F.oddRow _ _ _).mpr ⟨lit,rfl⟩)
  · have t : 2*h+(i+1)=2*(h+m)+2 := by omega
    have p : shiftPoint h (roofPoint h i) = west (evenTip ((↑(h+m):Int)+1) ((m:Int)+1)) := by
      simp only [shiftPoint,roofPoint,west,evenTip,Prod.mk.injEq]
      omega
    have q : shiftPoint h (roofPoint h (i+1)) = evenTip ((↑(h+m):Int)+1) ((m:Int)+1) := by
      simp only [shiftPoint,roofPoint,evenTip,Prod.mk.injEq]
      omega
    have l : pascal (h+m) ((m:Int)+1-1)=true := by simpa using lit
    rw [t,p,q]
    exact F.edgeSym _ _ _ ((F.evenRow _ _ _).mpr (.inr ⟨l,rfl⟩))

theorem roof_as_point {h : Nat} {p : P} (P : onLeftRoof h p) (x : 0 ≤ p.1) :
    p=roofPoint h p.1.toNat := by
  rcases p with ⟨a,b⟩
  apply Prod.ext
  · exact (Int.toNat_of_nonneg x).symm
  · simp only [roofPoint,Int.toNat_of_nonneg x]
    exact P

theorem actual_left_roof_edges (F : Flow N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) p) (Q : onLeftRoof (2^k) q)
    (step : p.1=q.1+1 ∨ p.1=q.1-1) (P0 : 0 ≤ p.1) (Q0 : 0 ≤ q.1)
    (P1 : p.1 ≤ (t:Int)) (Q1 : q.1 ≤ (t:Int)) (T : t ≤ 2*2^k) :
    shiftHistory N (2^k) t p q := by
  let h := (2:Nat)^k
  have hpos : 0 < h := Nat.pow_pos (by decide)
  let i := p.1.toNat
  let j := q.1.toNat
  have xi : (i:Int)=p.1 := Int.toNat_of_nonneg P0
  have xj : (j:Int)=q.1 := Int.toNat_of_nonneg Q0
  change t ≤ 2*h at T
  have pEq : p=roofPoint h i := roof_as_point P P0
  have qEq : q=roofPoint h j := roof_as_point Q Q0
  have eq : i=j+1 ∨ j=i+1 := by omega
  rcases eq with eq|eq
  · have a : j < 2*h := by omega
    have e := touched_at_roof_birth F k j a
    rw [pEq,qEq,eq]
    exact F.edgeSym _ _ _ (edge_stays_le F (by omega) (by omega) e)
  · have a : i < 2*h := by omega
    have e := touched_at_roof_birth F k i a
    rw [pEq,qEq,eq]
    exact edge_stays_le F (by omega) (by omega) e

theorem actual_right_roof_edges (F : Flow N) (S : reflectInvariant N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) (mirrorPoint p)) (Q : onLeftRoof (2^k) (mirrorPoint q))
    (step : p.2=q.2+1 ∨ p.2=q.2-1) (P0 : 0 ≤ p.2) (Q0 : 0 ≤ q.2)
    (P1 : p.2 ≤ (t:Int)) (Q1 : q.2 ≤ (t:Int)) (T : t ≤ 2*2^k) :
    shiftHistory N (2^k) t p q := by
  have e := actual_left_roof_edges F k t P Q step P0 Q0 P1 Q1 T
  exact S _ _ _ e

theorem actual_shifted_no_capped_edge (F : PhaseRows N) (h t : Nat) (H : 1 ≤ h)
    (B : onlyExtreme N h) (R : occupiedRear N h) (E : emptyCapEdges N h)
    {p q : P} (pCap : height p=(h:Int)) (qCap : height q=(h:Int))
    (px : 0 ≤ p.1) (py : 0 ≤ p.2) (qx : 0 ≤ q.1) (qy : 0 ≤ q.2) :
    ¬shiftHistory N h t p q := by
  apply no_interior_cap_edge F h t H B R E
  all_goals unfold height shiftPoint at *; omega


end NarrowLastSeven


namespace NarrowLastSeven

def insideRoom (h : Nat) (p : P) : Prop :=
  (h:Int) < height p ∧ 2*p.2-p.1 < 2*(h:Int) ∧ 2*p.1-p.2 < 2*(h:Int)
def onLeftSide (h : Nat) (p : P) : Prop := 2*(h:Int) ≤ 2*p.2-p.1
def nozzle (h t : Nat) (p q : P) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ m < h ∧ t=2*m ∧
    p=(2*(m:Int),(h:Int)+m) ∧ q=(2*(m:Int)+1,(h:Int)+m-1)

theorem insideRoom_pos {h : Nat} {p : P} (r : insideRoom h p) :
    0 < p.1 ∧ 0 < p.2 := by
  unfold insideRoom height at r
  omega

theorem relative_birth_height (F : Flow N) (h n : Nat) {p q : P}
    (f : shiftHistory N h n p q) : height p ≤ (h:Int)+(3*(n:Int)+1)/2 := by
  have b := F.heightBound (2*h+n) (shiftPoint h p) (shiftPoint h q) f
  simp only [height,ceiling,shiftPoint,Int.natCast_mul,Int.natCast_add] at b ⊢
  omega

theorem not_rail_jump {h n : Nat} {p q : P} (S : onLeftSide h p)
    (Q : insideRoom h q) (R : ¬onLeftRoof h p) (B : height p ≤ (h:Int)+(3*(n:Int)+1)/2)
    (M : diagMove p q ∨ axisMove p q) :
    q.1=p.1+1 ∧ q.2=p.2-1 ∧
    onLeftRoof h (p.1,q.2) ∧ onLeftRoof h (q.1,p.2) ∧
    0 ≤ p.1 ∧ 0 ≤ q.1 ∧ p.1 ≤ (n:Int) ∧ q.1 ≤ (n:Int) := by
  have pp := insideRoom_pos Q
  unfold onLeftSide insideRoom height onLeftRoof diagMove axisMove at *
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  dsimp at *
  omega

theorem left_base_neighbor (F : Flow N) (k : Nat) :
    let h := (2:Nat)^k
    N (2*h) (shiftPoint h (roofPoint h 0)) (south (shiftPoint h (roofPoint h 0))) := by
  let h := (2:Nat)^k
  have pos : 0 < h := Nat.pow_pos (by decide)
  have mS : (↑(h-1):Int)+1=(h:Int) := by omega
  have ph : shiftPoint h (roofPoint h 0)=evenTip ((↑(h-1):Int)+1) 0 := by
    rw [mS]
    exact Prod.ext (by dsimp [shiftPoint,roofPoint,evenTip]; omega)
      (by dsimp [shiftPoint,roofPoint,evenTip]; omega)
  have lit : pascal (h-1) 0=true := (pascal_succ_pow k 0).mpr ⟨Int.le_refl _,by omega⟩
  change N (2*h) (shiftPoint h (roofPoint h 0)) (south (shiftPoint h (roofPoint h 0)))
  rw [ph,show 2*h=2*(h-1)+2 by omega]
  exact (F.evenRow _ _ _).mpr (.inl ⟨lit,rfl⟩)

theorem free_left_enters_nozzle (F : PhaseRows N) (k n : Nat) {u p q : P}
    (T : n < 2*2^k) (S : onLeftSide (2^k) p) (Q : insideRoom (2^k) q)
    (f : free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    nozzle (2^k) n p q := by
  let h := (2:Nat)^k
  have hpos : 0 < h := Nat.pow_pos (by decide)
  change n < 2*h at T
  change onLeftSide h p at S
  change insideRoom h q at Q
  change free N (2*h+n) u (shiftPoint h p) (shiftPoint h q) at f
  change nozzle h n p q
  have mu := phaseUnit F (by omega) f
  have motion : diagMove p q ∨ axisMove p q := by
    unfold diagMove axisMove shiftPoint at *
    omega
  have ht : height p ≤ (h:Int)+(3*(n:Int)+1)/2 := by
    have b := F.flow.heightBound (2*h+n) (shiftPoint h p) u (touches f)
    simp only [height,ceiling,shiftPoint,Int.natCast_mul,Int.natCast_add] at b ⊢
    omega
  by_cases on : onLeftRoof h p
  · have P0 : 0 ≤ p.1 := by
      have p0 := (insideRoom_pos Q).1
      unfold diagMove axisMove at motion
      omega
    let i := p.1.toNat
    have pEq : p=roofPoint h i := roof_as_point on P0
    have px : (i:Int)=p.1 := Int.toNat_of_nonneg P0
    have time : i ≤ n := by
      rw [pEq] at ht
      simp only [roofPoint,height] at ht
      omega
    have uniq : ∀ v, N (2*h+n) (shiftPoint h (roofPoint h i)) v ↔ v=u := by
      rw [←pEq]
      exact f.2.1
    have exactTime : i=n := by
      by_cases ne : i=n
      · exact ne
      · have high : i < n := Nat.lt_of_le_of_ne time ne
        have after : shiftHistory N h n (roofPoint h i) (roofPoint h (i+1)) := by
          have E := touched_at_roof_birth F.flow k i (by omega)
          exact edge_stays_le F.flow (by omega) (by omega) E
        have u1 := (uniq _).mp after
        by_cases zi : i=0
        · have old : N (2*h+n) (shiftPoint h (roofPoint h i))
                (south (shiftPoint h (roofPoint h i))) := by
            rw [zi]
            exact edge_stays F.flow (2*h) n (by omega) (left_base_neighbor F.flow k)
          have u2 := (uniq _).mp old
          have e := congrArg Prod.fst (u1.trans u2.symm)
          simp only [roofPoint,shiftPoint,south] at e
          omega
        · have old : shiftHistory N h n (roofPoint h i) (roofPoint h (i-1)) := by
            have E := touched_at_roof_birth F.flow k (i-1) (by omega)
            rw [show i-1+1=i by omega] at E
            exact F.flow.edgeSym _ _ _ (edge_stays_le F.flow (by omega) (by omega) E)
          have u2 := (uniq _).mp old
          have e := congrArg Prod.fst (u1.trans u2.symm)
          simp only [roofPoint,shiftPoint] at e
          omega
    rw [exactTime] at pEq uniq
    have tr := f.2.2.1
    rw [pEq] at tr
    by_cases N0 : n=0
    · rw [N0] at uniq tr
      have u0 := (uniq _).mp (by simpa using left_base_neighbor F.flow k)
      rw [←u0] at tr
      rw [pEq] at S
      have j := (branch_S _ _).mp tr
      simp only [shiftPoint,roofPoint] at j
      unfold insideRoom height at Q
      omega
    · have cap := touched_at_roof_birth F.flow k (n-1) (by omega)
      rw [show n-1+1=n by omega] at cap
      have u0 := (uniq _).mp (F.flow.edgeSym _ _ _ cap)
      rw [←u0] at tr
      let m := n/2
      rcases show n=2*m ∨ n=2*m+1 by omega with even|odd
      · have p0 : p=(2*(m:Int),(h:Int)+m) := by
          rw [pEq,even]
          simp only [roofPoint,Prod.mk.injEq]
          omega
        have step : shiftPoint h (roofPoint h (n-1)) = west (shiftPoint h (roofPoint h n)) := by
          simp only [shiftPoint,roofPoint,west,Prod.mk.injEq]
          omega
        rw [step] at tr
        have turn := (branch_W _ _).mp tr
        have q0 : q=(2*(m:Int)+1,(h:Int)+m-1) := by
          rw [←pEq,p0] at turn
          simp only [shiftPoint] at turn
          unfold insideRoom height at Q
          exact Prod.ext (by omega) (by omega)
        exact ⟨m,by omega,by omega,even,p0,q0⟩
      · have step : shiftPoint h (roofPoint h (n-1)) = west (south (shiftPoint h (roofPoint h n))) := by
          simp only [shiftPoint,roofPoint,west,south,Prod.mk.injEq]
          omega
        rw [step] at tr
        have turn := (branch_NE _ _).mp tr
        simp only [shiftPoint,roofPoint] at turn
        unfold insideRoom height at Q
        omega
  · have g := not_rail_jump S Q on ht motion
    have old := actual_left_roof_edges F.flow k n g.2.2.1 g.2.2.2.1
      (by omega) g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2 (by omega)
    have crossed : (shiftPoint h p).1 ≠ (shiftPoint h q).1 ∧
        (shiftPoint h p).2 ≠ (shiftPoint h q).2 := by unfold shiftPoint; omega
    have O := f.2.2.2.2
    exact False.elim (O ⟨crossed.1,crossed.2,old⟩)

end NarrowLastSeven


namespace NarrowLastSeven

theorem pascal_low_block (k a j : Nat) (A0 : a < 2^k) (J0 : j < 2^k) :
    pascal ((2:Nat)^k+a) (j:Int)=pascal a (j:Int) := by
  induction k generalizing a j with
  | zero =>
    have a0 : a=0 := by simp at A0; omega
    have j0 : j=0 := by simp at J0; omega
    subst a j
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at A0 J0 ⊢
    let a' := a/2
    let j' := j/2
    have old := ih a' j' (by omega) (by omega)
    rcases show a=2*a' ∨ a=2*a'+1 by omega with even|odd
    · have na : 2^k*2+a=2*(2^k+a') := by omega
      rcases show j=2*j' ∨ j=2*j'+1 by omega with ev|od
      · have nj : (j:Int)=2*(j':Int) := by omega
        rw [na,nj,even,(pascal_double _ _).1,(pascal_double _ _).1,old]
      · have nj : (j:Int)=2*(j':Int)+1 := by omega
        rw [na,nj,even,(pascal_double _ _).2,(pascal_double _ _).2]
    · have na : 2^k*2+a=2*(2^k+a')+1 := by omega
      rcases show j=2*j' ∨ j=2*j'+1 by omega with ev|od
      · have nj : (j:Int)=2*(j':Int) := by omega
        rw [na,nj,odd,(pascal_double_succ _ _).1,(pascal_double_succ _ _).1,old]
      · have nj : (j:Int)=2*(j':Int)+1 := by omega
        rw [na,nj,odd,(pascal_double_succ _ _).2,(pascal_double_succ _ _).2,old]

theorem left_nozzle_free (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    free N (2*2^k+n) (west (shiftPoint (2^k) p)) (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
  let h := (2:Nat)^k
  change nozzle h n p q at J
  obtain ⟨m,m0,M,rfl,rfl,rfl⟩ := J
  let a := h+m-1
  let p := shiftPoint h (2*(m:Int),(h:Int)+m)
  let q := shiftPoint h (2*(m:Int)+1,(h:Int)+m-1)
  change free N (2*h+2*m) (west p) p q
  have t : 2*h+2*m=2*a+2 := by omega
  have ha : ((a:Int)+1)=(h:Int)+m := by omega
  have ep : p=evenTip ((a:Int)+1) (m:Int) := by
    simp only [p,shiftPoint,evenTip,Prod.mk.injEq]
    omega
  have yes : pascal a ((m:Int)-1)=true := by
    have lit := pascal_pow_prefix k (m-1) (by omega)
    rw [show a=h+(m-1) by omega,show (m:Int)-1=↑(m-1:Nat) by omega]
    exact lit
  have no : pascal a (m:Int)=false := by
    have g := pascal_low_block k (m-1) m (by omega) M
    rw [show a=h+(m-1) by omega,g]
    cases test : pascal (m-1) (m:Int)
    · rfl
    · have b := (pascal_range _ _ test).2
      omega
  have s : single N (2*h+2*m) p (west p) := by
    intro u
    rw [t,ep,F.evenRow]
    simp [no,yes]
  have ac : active p := by
    rw [ep,evenTip_active (by omega)]
    omega
  have tr : turn (west p) p q := by
    apply (branch_W _ _).mpr
    simp only [p,q,shiftPoint]; omega
  have bd : ¬N (2*h+2*m) p q := by
    intro e
    have ee := congrArg Prod.snd ((s _).mp e)
    simp only [p,q,shiftPoint,west] at ee
    omega
  have bc : ¬(p.1≠q.1 ∧ p.2≠q.2 ∧ N (2*h+2*m) (p.1,q.2) (q.1,p.2)) := by
    rintro ⟨_,_,e⟩
    have hh := F.heightBound _ _ _ (F.edgeSym _ _ _ e)
    rw [t,ceiling_even] at hh
    simp only [p,q,shiftPoint,height] at hh
    omega
  exact ⟨ac,s,tr,bd,bc⟩

theorem left_nozzle_old_absent (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    ¬shiftHistory N (2^k) n p q := (left_nozzle_free F k n J).2.2.2.1

theorem left_nozzle_born (F : Flow N) (k n : Nat) {p q : P} (J : nozzle (2^k) n p q) :
    shiftHistory N (2^k) (n+1) p q := by
  have f := left_nozzle_free F k n J
  have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  change N (2*2^k+n+1) (shiftPoint (2^k) p) (shiftPoint (2^k) q)
  apply (F.nextNear (2*2^k+n) _ _ (by omega)).mpr
  exact .inr (.inl ⟨_,f⟩)

end NarrowLastSeven


namespace NarrowLastSeven

theorem mirror_involution (p : P) : mirrorPoint (mirrorPoint p)=p := by
  cases p
  rfl

theorem reflect_valid_turn {u p q : P} (ne : u≠p) (T : turn u p q) :
    turn (mirrorPoint u) (mirrorPoint p) (mirrorPoint q) := by
  rcases u with ⟨x,y⟩
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [turn,mirrorPoint,ne_eq,Prod.mk.injEq] at *
  by_cases dx : a-x=0 <;> by_cases dy : b-y=0 <;> simp [dx,dy] at T ⊢ <;> omega

theorem reflect_valid_free (F : Flow N) (S : reflectInvariant N) {t : Nat} {u p q : P}
    (ne : u≠p) (f : free N t u p q) :
    free N t (mirrorPoint u) (mirrorPoint p) (mirrorPoint q) := by
  have ac : active (mirrorPoint p) := by
    rcases p with ⟨a,b⟩
    have h := f.1
    simp only [active,mirrorPoint,ne_eq,Prod.mk.injEq] at h ⊢
    omega
  have E : single N t (mirrorPoint p) (mirrorPoint u) := by
    intro v
    constructor
    · intro e
      have e' := S _ _ _ e
      rw [mirror_involution] at e'
      have c := (f.2.1 _).mp e'
      have c' := congrArg mirrorPoint c
      rwa [mirror_involution] at c'
    · rintro rfl
      exact S _ _ _ (touches f)
  have old : ¬N t (mirrorPoint p) (mirrorPoint q) := by
    intro edge
    have o := S _ _ _ edge
    simp only [mirror_involution] at o
    exact f.2.2.2.1 o
  have blocked : ¬((mirrorPoint p).1≠(mirrorPoint q).1 ∧
      (mirrorPoint p).2≠(mirrorPoint q).2 ∧
      N t ((mirrorPoint p).1,(mirrorPoint q).2) ((mirrorPoint q).1,(mirrorPoint p).2)) := by
    rintro ⟨h₁,h₂,edge⟩
    have cross := F.edgeSym _ _ _ (S _ _ _ edge)
    exact f.2.2.2.2 ⟨h₂,h₁,cross⟩
  exact ⟨ac,E,reflect_valid_turn ne f.2.2.1,old,blocked⟩

theorem free_parent_ne (F : PhaseRows N) {t : Nat} {u p q : P}
    (T : 2 ≤ t) (f : free N t u p q) : u≠p := by
  have fr : free N (t-1+1) u p q := by
    rwa [show t-1+1=t by omega]
  obtain ⟨_,prev⟩ := F.flow.incoming (t-1) _ _ _ (by omega) fr
  have m := phaseUnit F (by omega) prev
  rintro rfl
  unfold diagMove axisMove at m
  omega

def allNozzles (h n : Nat) (p q : P) : Prop :=
  nozzle h n p q ∨ nozzle h n (mirrorPoint p) (mirrorPoint q)

theorem jet_has_actual_free (F : Flow N) (S : reflectInvariant N) (k n : Nat)
    {p q : P} (J : allNozzles (2^k) n p q) :
    ∃ u, free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q) := by
  rcases J with l|r
  · exact ⟨_,left_nozzle_free F k n l⟩
  · have f := left_nozzle_free F k n r
    have e : west (shiftPoint (2^k) (mirrorPoint p)) ≠ shiftPoint (2^k) (mirrorPoint p) := by
      intro eq
      have h := congrArg Prod.fst eq
      simp only [west] at h
      omega
    have fr := reflect_valid_free F S e f
    exact ⟨_,fr⟩

theorem outside_offer_is_jet (F : PhaseRows N) (S : reflectInvariant N) (k n : Nat)
    (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k))
    {u p q : P} (T : n < 2*2^k) (P : ¬insideRoom (2^k) p) (Q : insideRoom (2^k) q)
    (f : free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    allNozzles (2^k) n p q := by
  let h : Nat := 2^k
  have hp : 0 < h := Nat.pow_pos (by decide)
  change n < 2*h at T
  change ¬insideRoom h p at P
  change insideRoom h q at Q
  have sides : onLeftSide h p ∨ onLeftSide h (mirrorPoint p) := by
    cases n with
    | zero =>
      rcases B _ _ _ f with l|r
      · simp only [shiftPoint,Prod.mk.injEq] at l
        simp only [onLeftSide,mirrorPoint]
        omega
      · simp only [shiftPoint,Prod.mk.injEq] at r
        simp only [onLeftSide,mirrorPoint]
        omega
    | succ n =>
      have D := all_free_beyond_rear F h n (by omega) B R f
      simp only [height,shiftPoint] at D
      simp only [insideRoom,height] at P
      simp only [onLeftSide,mirrorPoint]
      omega
  rcases sides with l|r
  · exact .inl (free_left_enters_nozzle F k n T l Q f)
  · have m := reflect_valid_free F.flow S (free_parent_ne F (by omega) f) f
    have Q' : insideRoom h (mirrorPoint q) := by
      simpa only [insideRoom,height,mirrorPoint,Int.add_comm, and_comm, and_left_comm] using Q
    exact .inr (free_left_enters_nozzle F k n T r Q' m)

theorem candidates_never_cross (F : PhaseRows N) {t : Nat} {u v p q : P} (T : 1 ≤ t)
    (f : free N t u p q) (D : p.1≠q.1 ∧ p.2≠q.2) :
    ¬(free N t v (p.1,q.2) (q.1,p.2) ∨ free N t v (q.1,p.2) (p.1,q.2)) := by
  by_cases O : t%2=1
  · have eq : t=2*(t/2)+1 := by omega
    have d := F.axis _ _ _ _ (eq ▸ f)
    unfold axisMove at d
    omega
  · have eq : t=2*(t/2-1)+2 := by omega
    rw [eq] at f ⊢
    have first := F.evenPaint _ _ _ _ f
    have move := F.diag _ _ _ _ f
    rintro (g|g)
    all_goals
      have next := F.evenPaint _ _ _ _ g
      unfold diagMove height at *
      omega

end NarrowLastSeven

end

section

namespace NarrowLastSeven

def liftSide (h : Int) (p : P) : P := (h+p.1,2*h+p.2)
def lowerSide (h : Int) (p : P) : P := (p.1-h,p.2-2*h)
def inLeftSide (h : Int) (p : P) : Prop := 3*h ≤ 2*p.2-p.1

theorem lift_lower (h : Int) (p : P) : liftSide h (lowerSide h p) = p := by
  simp only [liftSide,lowerSide,Prod.ext_iff]; omega

theorem side_shift_turn (h : Int) (u p q : P) :
    turn (liftSide h u) (liftSide h p) (liftSide h q) ↔ turn u p q := by
  unfold turn
  simp only [liftSide]
  have a (x y : Int) : h+x-(h+y)=x-y := by omega
  have b (x y : Int) : 2*h+x-(2*h+y)=x-y := by omega
  simp only [a,b]

theorem side_entry_clock {h : Nat} {p v : P} (A : active p)
    (cap : height p ≤ 6*(h:Int)) (left : inLeftSide h p) (notSame : ¬inLeftSide h v)
    (axis : axisMove v p) (off : p.1≠p.2) :
    (∃ i : Nat, i < h ∧ p=liftSide h (2*(i:Int),i)) ∨
    (∃ i : Nat, 0 < i ∧ i ≤ h ∧ p=liftSide h (2*(i:Int)-1,i)) := by
  let i : Int := p.2-2*(h:Int)
  have u := axis
  simp only [axisMove,active, height,inLeftSide] at A cap left notSame u
  have limiting : 2*p.2-p.1 = 3*(h:Int) ∨ 2*p.2-p.1=3*(h:Int)+1 := by omega
  rcases limiting with l|l
  · have i0 : 0 ≤ i := by unfold i; omega
    have iy : ((i.toNat:Nat):Int)=i := Int.toNat_of_nonneg i0
    refine .inl ⟨i.toNat,?_,?_⟩
    · unfold i at *; omega
    · simp only [liftSide,Prod.ext_iff,iy]; unfold i; omega
  · have i0 : 0 < i := by unfold i; omega
    have iy : ((i.toNat:Nat):Int)=i := Int.toNat_of_nonneg (by omega)
    refine .inr ⟨i.toNat,?_,?_,?_⟩
    · omega
    · unfold i at *; omega
    · simp only [liftSide,Prod.ext_iff,iy]; unfold i; omega

structure SideSnapshot (N : G) (h : Nat) : Prop where
  copy : ∀ p q, N (2*h) p q → N (4*h) (liftSide h p) (liftSide h q)
  beforeBirth : ∀ u p q, free N (4*h-1) u (liftSide h p) (liftSide h q) →
    inLeftSide h (liftSide h p) → inLeftSide h (liftSide h q) → N (2*h) q p
  roofEven : ∀ i : Nat, i < h → touched N (4*h-1) (liftSide h (2*(i:Int),i))
  roofOdd : ∀ i : Nat, 0 < i → i ≤ h → touched N (4*h-1) (liftSide h (2*(i:Int)-1,i))

def trappedAt (N : G) (h : Nat) : Prop :=
  ∀ u p q, active p → single N (2*h) p u → turn u p q →
  p ≠ ((h:Int),2*(h:Int)) → p ≠ (2*(h:Int),(h:Int)) →
    p.1≠q.1 ∧ p.2≠q.2 ∧ N (2*h) (p.1,q.2) (q.1,p.2)

theorem side_terminal_handoff (F : PhaseRows N) {h : Nat} (H : 0 < h)
    (S : SideSnapshot N h) (earlier : trappedAt N h)
    {u p q : P} (f : free N (4*h) u p q)
    (off : p.1 ≠ p.2) (left : inLeftSide h p) :
    p=(2*(h:Int),4*(h:Int)) := by
  have d : (4*h-1)+1=4*h := by omega
  have nf : free N ((4*h-1)+1) u p q := by rwa [d]
  obtain ⟨w,g⟩ := F.flow.incoming (4*h-1) u p q (by omega) nf
  have cap := F.flow.heightBound _ _ _ (touches f)
  have c : ceiling (4*h)=6*(h:Int) := by unfold ceiling; omega
  rw [c] at cap
  have B : inLeftSide h u := by
    apply Classical.byContradiction
    intro outside
    have ag : axisMove u p := F.axis (2*h-1) w u p
      (by rwa [show 2*(2*h-1)+1=4*h-1 by omega])
    have before : ¬touched N (4*h-1) p := F.flow.newborn (4*h-1) u p q (by omega) nf
    rcases side_entry_clock f.1 cap left outside ag off with ⟨i,b,rfl⟩|⟨i,b,c,rfl⟩
    · exact before (S.roofEven i b)
    · exact before (S.roofOdd i b c)
  obtain ⟨p0,rfl⟩ : ∃ p0, p=liftSide h p0 := ⟨_,(lift_lower _ _).symm⟩
  obtain ⟨u0,rfl⟩ : ∃ u0, u=liftSide h u0 := ⟨_,(lift_lower _ _).symm⟩
  obtain ⟨q0,rfl⟩ : ∃ q0, q=liftSide h q0 := ⟨_,(lift_lower _ _).symm⟩
  have v := S.beforeBirth w u0 p0 g B left
  have s : single N (2*h) p0 u0 := by
    intro k
    constructor
    · intro n
      have m := (f.2.1 (liftSide h k)).mp (S.copy p0 k n)
      simp only [liftSide,Prod.ext_iff] at m ⊢
      omega
    · rintro rfl
      exact v
  have act : active p0 := by
    have ac := f.1
    have nz : p0 ≠ (0,0) := by
      rintro rfl
      have be := S.roofEven 0 (by omega)
      apply (F.flow.newborn (4*h-1) _ _ _ (by omega) nf)
      simpa only [Int.natCast_zero,Int.mul_zero] using be
    unfold active
    refine ⟨nz,?_,?_⟩
    · simp only [inLeftSide,liftSide] at left
      omega
    · simp only [active,liftSide] at ac
      omega
  have turn0 : turn u0 p0 q0 := (side_shift_turn _ _ _ _).mp f.2.2.1
  by_cases a : p0 = ((h:Int),2*(h:Int))
  · subst p0
    simp only [liftSide,Prod.mk.injEq]
    omega
  · by_cases pR : p0 = (2*(h:Int),(h:Int))
    · subst p0
      simp only [liftSide] at off
      omega
    · obtain ⟨x,y,blocker⟩ := earlier u0 p0 q0 act s turn0 a pR
      apply False.elim
      apply f.2.2.2.2
      refine ⟨?_,?_,?_⟩
      · simp only [liftSide]; omega
      · simp only [liftSide]; omega
      · exact S.copy _ _ blocker


end NarrowLastSeven


namespace NarrowLastSeven

def seedTipModel (N : G) : Prop :=
  ∀ u p q, free N 1 u p q → u=(0,0) ∧ p=(1,1)

theorem turn_ne_backward {p u q : P} (T : turn u p q) : q≠u := by
  rintro rfl
  unfold turn at T
  dsimp at T
  split at T
  · omega
  · split at T <;> omega

theorem onlyExtreme_implies_trapped {N : G} {h : Nat} (D : onlyExtreme N h) :
    trappedAt N h := by
  intro u p q A S T l r
  by_cases diag : p.1≠q.1 ∧ p.2≠q.2 ∧ N (2*h) (p.1,q.2) (q.1,p.2)
  · exact diag
  · have no : ¬N (2*h) p q := fun g=>turn_ne_backward T ((S _).mp g)
    have freeP : free N (2*h) u p q := ⟨A,S,T,no,diag⟩
    exact False.elim ((D _ _ _ freeP).elim l r)


end NarrowLastSeven

namespace NarrowLastSeven
theorem original_dyadic_rear (F : Flow N) (k : Nat) : occupiedRear N (2^k) := by
  let h : Nat := 2^k
  let a := h-1
  have pos : 0 < h := Nat.pow_pos (by decide)
  have hA : (a:Int)+1=(h:Int) := by omega
  have te : 2*h=2*a+2 := by omega
  intro p act near cap
  let j := p.1-(h:Int)
  have hJ : ∀ {i : Int}, 0 ≤ i → i < (h:Int) → pascal a i=true :=
    fun x y=>(pascal_succ_pow k _).mpr ⟨x,y⟩
  by_cases high : height p=3*(h:Int)
  · have p0 : p=evenTip ((a:Int)+1) j := by
      rw [hA]
      exact top_even _ _ high
    have b := (evenTip_active (m:=((a:Int)+1)) (j:=j) (by omega)).mp (p0 ▸ act)
    rw [te,p0]
    by_cases endj : j=(h:Int)
    · exact ⟨west _,(F.evenRow a j _).mpr (.inr ⟨hJ (by omega) (by omega),rfl⟩)⟩
    · exact ⟨south _,(F.evenRow a j _).mpr (.inl ⟨hJ (by omega) (by omega),rfl⟩)⟩
  · have low : height p=3*(a:Int)+2 := by omega
    have p0 : p=oddTip (a:Int) j := by
      have e : j=p.1-(a:Int)-1 := by omega
      rw [e]
      exact top_odd _ _ low
    have r : 0 ≤ j ∧ j < (h:Int) := by
      have v : active (oddTip (a:Int) j) := p0 ▸ act
      simp only [active,oddTip] at v
      omega
    have prev : N (2*a+1) p (west (south p)) := by
      rw [p0]
      exact (F.oddRow a j _).mpr ⟨hJ r.1 r.2,rfl⟩
    exact ⟨_,edge_stays_le F (by omega) (by omega) prev⟩


end NarrowLastSeven

end

section

-- Credit: @yxchen-leo
-- Source: https://oeis.org/A194697
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/327004
-- Source: https://github.com/yxchen-leo/open-math-agents/blob/f77653c7565af3081d5e2f1bde122deea03a0af9/research/oeis-a194697/proposal-327004/DyadicTopTwo.lean

/-!
# The top two rows of the narrow D-toothpick system

Proof of H2 of Qwert-ly's reduction. This is the independent front
argument in the earlier fork record linked above. It uses the endpoint
process in the catalogue and has no dependency on A194443.

A phase invariant makes adjacent steps alternate between diagonal and
axial motion. The front then evolves by the Pascal recurrence modulo
two. The row numbered 2^k - 1 is full. At the following axial step
every interior landing site has two incoming edges and the extreme
sites have one each. We also bound both endpoint heights of every old
edge. These assertions include k = 0.
-/

open OMA.S_oeis_a194697 Finset
namespace DyadicTopTwo

/-! ## Elementary graph geometry -/

abbrev Net := Finset Edge
abbrev Mask := Point → Bool

def ht (p : Point) : ℤ := p.1 + p.2

def Adj (p q : Point) : Prop :=
  p ≠ q ∧ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1

def Near (E : Net) (p u : Point) : Prop := u ∈ neighbors E p

def Turn (u p q : Point) : Prop :=
  (q.1 - p.1, q.2 - p.2) ∈ branchDirs (p.1 - u.1, p.2 - u.2)

def Allowed (E : Net) (e : Edge) : Prop :=
  e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E)

def Offer (a : Mask) (E : Net) (u p q : Point) : Prop :=
  a p = true ∧ neighbors E p = {u} ∧ Turn u p q ∧ Allowed E (mkEdge p q)

def Free (a : Mask) (E : Net) : Net :=
  (rawCandidates a E).filter (fun e => e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E))

lemma adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  exact ⟨Ne.symm h.1, by omega⟩

lemma turn_step {u p q : Point} (a : Adj p u) (b : Turn u p q) : Adj p q := by
  simp only [Adj, ne_eq, Prod.ext_iff] at a ⊢
  unfold Turn branchDirs at b
  split at b
  · simp at b
    omega
  split at b <;> simp at b <;> omega

lemma edge_cases (p q : Point) :
    mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  unfold mkEdge
  split <;> simp

lemma edge_comm (p q : Point) : mkEdge p q = mkEdge q p := by
  unfold mkEdge
  split <;> split <;> simp only [Prod.ext_iff] <;> omega

lemma edge_eq (p q r s : Point) :
    mkEdge p q = mkEdge r s ↔ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  constructor
  · intro h
    rcases edge_cases p q with a|a <;> rcases edge_cases r s with b|b <;>
      rw [a,b] at h <;> simp only [Prod.mk.injEq] at h <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact edge_comm _ _

lemma edge_norm (p q : Point) :
    mkEdge (mkEdge p q).1 (mkEdge p q).2 = mkEdge p q := by
  rcases edge_cases p q with h|h <;> rw [h] <;> dsimp
  · exact h
  · exact (edge_comm _ _).trans h

lemma edge_diag (p q : Point) :
    isDiag (mkEdge p q) = true ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases edge_cases p q with h|h <;> rw [h] <;> simp [isDiag, ne_comm]

lemma edge_cross (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  rcases edge_cases p q with h|h <;> rw [h]
  · rfl
  · exact edge_comm _ _

lemma near_iff {S : Net} {p u : Point} :
    Near S p u ↔ (p,u) ∈ S ∨ (u,p) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,he,eq⟩ := mem_image.mp (show u ∈ neighbors S p from h)
    simp only [mem_filter] at he
    rcases he with ⟨mem,rfl|rfl⟩
    · simp at eq
      subst u
      exact .inl mem
    · split at eq
      · dsimp at *
        subst_vars
        exact .inr mem
      · dsimp at eq
        subst u
        exact .inr mem
  · rintro (h|h)
    · exact mem_image.mpr ⟨(p,u), mem_filter.mpr ⟨h,.inl rfl⟩, by simp⟩
    · refine mem_image.mpr ⟨(u,p), mem_filter.mpr ⟨h,.inr rfl⟩, ?_⟩
      by_cases a : u = p <;> simp [a]

lemma edge_near {S : Net} {p u : Point} (h : mkEdge p u ∈ S) : Near S p u := by
  apply near_iff.mpr
  rcases edge_cases p u with a|a <;> rw [a] at h <;> tauto

lemma near_union {S T : Net} {p u : Point} :
    Near (S ∪ T) p u ↔ Near S p u ∨ Near T p u := by
  simp only [near_iff,mem_union]
  tauto

lemma near_symm {S : Net} {p u : Point} (a : Near S p u) : Near S u p := by
  rw [near_iff] at *
  tauto

lemma near_mono {S T : Net} {p u : Point} (sub : S ⊆ T) (a : Near S p u) :
    Near T p u := by
  rw [near_iff] at *
  exact Or.imp (@sub _) (@sub _) a

lemma near_single {S : Net} {p u : Point} :
    neighbors S p = {u} ↔ ∀ w, Near S p w ↔ w = u := by
  simp only [Near, Finset.ext_iff,mem_singleton]

lemma Offer.touch {a : Mask} {S : Net} {u p q : Point} (o : Offer a S u p q) :
    Near S p u := (near_single.mp o.2.1 u).mpr rfl

lemma offer_back {a : Mask} {S T : Net} {u p q w : Point}
    (sub : S ⊆ T) (o : Offer a T u p q) (h : Near S p w) : Offer a S u p q := by
  have eq := (near_single.mp o.2.1 w).mp (near_mono sub h)
  subst w
  exact ⟨o.1,near_single.mpr (fun z =>
    ⟨fun hz => (near_single.mp o.2.1 z).mp (near_mono sub hz), fun e => e.symm ▸ h⟩),
    o.2.2.1,fun he => o.2.2.2.1 (sub he),fun ⟨d,hc⟩ => o.2.2.2.2 ⟨d,sub hc⟩⟩

lemma free_iff {a : Mask} {S : Net} {e : Edge} :
    e ∈ Free a S ↔ ∃ u p q, Offer a S u p q ∧ e = mkEdge p q := by
  constructor
  · intro h
    obtain ⟨raw,ok⟩ := mem_filter.mp h
    obtain ⟨p,_,pt⟩ := mem_biUnion.mp raw
    dsimp only at pt
    split at pt
    · rename_i g
      obtain ⟨u,near,hu⟩ := mem_biUnion.mp pt
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
      refine ⟨u,p,(p.1+d.1,p.2+d.2),⟨g.2,?_,?_,ok⟩,rfl⟩
      · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr near) (by simp [g.1])).symm
      · simpa [Turn] using List.mem_toFinset.mp hd
    · simp at pt
  · rintro ⟨u,p,q,⟨act,nbr,turn,ok⟩,rfl⟩
    refine mem_filter.mpr ⟨?_,ok⟩
    apply mem_biUnion.mpr
    have adj : Near S p u := (near_single.mp nbr u).mpr rfl
    refine ⟨p,?_,?_⟩
    · rcases near_iff.mp adj with h|h
      · exact mem_biUnion.mpr ⟨(p,u),h,by simp⟩
      · exact mem_biUnion.mpr ⟨(u,p),h,by simp⟩
    · dsimp only
      rw [if_pos ⟨by simp [nbr],act⟩]
      refine mem_biUnion.mpr ⟨u,adj,mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,?_⟩⟩
      simp

lemma near_free {a : Mask} {E : Net} {p q : Point} (h : Near (Free a E) p q) :
    ∃ u, Offer a E u p q ∨ Offer a E u q p := by
  have mem : mkEdge p q ∈ Free a E := by
    rcases near_iff.mp h with h|h
    · obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
    · rw [edge_comm]
      obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
  obtain ⟨u,x,y,o,g⟩ := free_iff.mp mem
  rcases (edge_eq _ _ _ _).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨u,by tauto⟩

def uncrossed (D : Net) : Net :=
  D.filter (fun e => ¬(isDiag e = true ∧ oppDiag e ∈ D))

lemma next_subset (a : Mask) (E : Net) : addedEdges a E ⊆ Free a E := filter_subset _ _

def Axial (p u : Point) : Prop := p.1 = u.1 ∨ p.2 = u.2

section

variable {p q u : Point}

lemma flip_axis (h : Adj p u) (v : Turn u p q) : Axial q p ↔ ¬Axial p u := by
  simp only [Adj,ne_eq,Prod.ext_iff] at h
  unfold Axial
  unfold Turn branchDirs at v
  split at v
  · simp at v
    omega
  split at v <;> simp at v <;> omega

end

/-! ## Orientation and parity prevent simultaneous crossings -/

section

def Phase (a : Mask) (E : Net) (t : ℕ) : Prop :=
  ∀ u p q, Offer a E u p q → Adj p u ∧ (Axial p u ↔ t%2 = 0) ∧
    ht p % 2 = ((t:ℤ)/2)%2

variable {E : Net} {a : Mask} {u p q : Point} {t m : ℕ}

theorem Phase.clear (h : Phase a E t) : addedEdges a E = Free a E := by
  change uncrossed (Free a E) = _
  apply filter_true_of_mem
  intro e he
  obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp he
  rintro ⟨d,hit⟩
  rw [edge_diag] at d
  rw [edge_cross] at hit
  obtain ⟨v,x,y,o',eq⟩ := free_iff.mp hit
  obtain ⟨adj,_,color⟩ := h _ _ _ o
  have size := turn_step adj o.2.2.1
  have same := (h _ _ _ o').2.2
  rcases (edge_eq _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [ht] at same color <;> unfold Adj at size <;> omega

theorem Phase.fresh (h : Phase a E t) (o : Offer a (step a E) u p q) (w : Point) :
    ¬Near E p w := by
  intro hit
  have old := offer_back (S:=E) (T:=step a E) subset_union_left o hit
  have mem : mkEdge p q ∈ Free a E := free_iff.mpr ⟨u,p,q,old,rfl⟩
  rw [← h.clear] at mem
  exact o.2.2.2.1 (mem_union_right E mem)

lemma Phase.incoming (h : Phase a E t) (o : Offer a (step a E) u p q) :
    ∃ w, Offer a E w u p := by
  have hit : Near (addedEdges a E) p u :=
    (near_union.mp o.touch).resolve_left (h.fresh o u)
  obtain ⟨w,g|g⟩ := near_free (near_mono (next_subset _ _) hit)
  · exact False.elim (h.fresh o w g.touch)
  · exact ⟨w,g⟩

theorem Phase.advance (h : Phase a E t) : Phase a (step a E) (t+1) := by
  intro u p q o
  obtain ⟨w,old⟩ := h.incoming o
  obtain ⟨adj,axis,color⟩ := h _ _ _ old
  have turn := old.2.2.1
  have size := adj_symm (turn_step adj turn)
  have key : Axial p u ↔ (t+1)%2 = 0 := by
    rw [flip_axis adj turn,axis]
    omega
  refine ⟨size,key,?_⟩
  unfold Axial at key
  unfold ht at *
  simp only [Adj,ne_eq,Prod.ext_iff] at size
  omega

end

theorem narrow_phase (t : ℕ) : Phase narrowActive ((step narrowActive)^[t] narrowSeed) (t+1) := by
  induction t with
  | zero =>
    change Phase narrowActive narrowSeed 1
    intro u p q o
    have a := near_iff.mp o.touch
    have b := (of_decide_eq_true o.1 :
      p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1).1
    simp [narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · simp [Adj,Axial,ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply' (step narrowActive) t]
    exact ih.advance

theorem narrow_unobstructed (t : ℕ) :
    let E := (step narrowActive)^[t] narrowSeed
    addedEdges narrowActive E = Free narrowActive E :=
  (narrow_phase t).clear

def narrowGraph (t : ℕ) : Net := (step narrowActive)^[t] narrowSeed

lemma narrow_succ (t : ℕ) : narrowGraph (t+1) = step narrowActive (narrowGraph t) :=
  Function.iterate_succ_apply' _ _ _

lemma narrow_bound (t : ℕ) (p u : Point) (hit : Near (narrowGraph t) p u) :
    ht p ≤ (3*((t:ℤ)+1)+1)/2 := by
  induction t generalizing p u with
  | zero =>
    have a := near_iff.mp hit
    simp [narrowGraph,narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t ih =>
    rw [narrow_succ] at hit
    rcases near_union.mp hit with h|h
    · have b := ih _ _ h
      omega
    obtain ⟨w,a|a⟩ := near_free (near_mono (next_subset _ _) h)
    · have b := ih _ _ a.touch
      omega
    have old := ih _ _ a.touch
    obtain ⟨s,type,_⟩ := narrow_phase t _ _ _ a
    have d := turn_step s a.2.2.1
    have turn := flip_axis s a.2.2.1
    unfold Axial at type turn
    unfold ht at *
    unfold Adj at d
    omega

/-! ## A Pascal recurrence for the two leading rows -/

def lamp : ℕ → ℤ → Prop
  | 0, j => j = 0
  | a+1, j => ¬ (lamp a j ↔ lamp a (j-1))

lemma lamp_range (a : ℕ) (j : ℤ) (h : lamp a j) : 0 ≤ j ∧ j ≤ a := by
  induction a generalizing j with
  | zero => simp only [lamp] at h; omega
  | succ a ih =>
    by_contra e
    apply h
    exact ⟨fun b => by have := ih _ b; omega, fun b => by have := ih _ b; omega⟩

lemma lamp_double (a : ℕ) (j : ℤ) :
    (lamp (2*a) (2*j) ↔ lamp a j) ∧ ¬lamp (2*a) (2*j+1) := by
  induction a generalizing j with
  | zero => simp only [lamp]; omega
  | succ a ih =>
    have h := ih j
    have g := ih (j-1)
    rw [show 2*(a+1)=2*a+1+1 by omega]
    simp only [lamp,show 2*j+1-1 = 2*j by omega,
      show 2*j-1 = 2*(j-1)+1 by omega,show 2*(j-1)+1-1 = 2*(j-1) by omega]
    tauto

lemma lamp_twice (a : ℕ) (j : ℤ) :
    (lamp (2*a+1) (2*j) ↔ lamp a j) ∧ (lamp (2*a+1) (2*j+1) ↔ lamp a j) := by
  have h := lamp_double a j
  have g := lamp_double a (j-1)
  simp only [lamp,show 2*j+1-1 = 2*j by omega,show 2*j-1 = 2*(j-1)+1 by omega]
  tauto

theorem lamp_full (k : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j < ((2^k : ℕ) : ℤ)) :
    lamp (2^k-1) j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hi
    simp only [pow_zero,Nat.sub_self,lamp]
    omega
  | succ k ih =>
    have p : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ] at hi
    rw [pow_succ,show (2:ℕ)^k*2-1=2*(2^k-1)+1 by omega]
    have h := lamp_twice (2^k-1) (j/2)
    have g := ih (j/2) (by omega) (by omega)
    rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
    · exact e.symm ▸ (h.1.mpr g)
    · exact e.symm ▸ (h.2.mpr g)

def tip (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+1-j)
def land (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+2-j)
def southwest (p : Point) : Point := (p.1-1,p.2-1)

lemma tip_active {a : ℕ} {j : ℤ} (h : lamp a j) : narrowActive (tip a j) = true := by
  have b := lamp_range a j h
  simp only [narrowActive,decide_eq_true_eq,tip,ne_eq,Prod.mk.injEq]
  omega

lemma land_active {a : ℕ} {j : ℤ} (h : lamp a j ∨ lamp a (j-1)) :
    narrowActive (land a j) = true := by
  simp only [narrowActive,decide_eq_true_eq,land,ne_eq,Prod.mk.injEq]
  rcases h with h|h <;> have b := lamp_range a _ h <;> omega

lemma new_high {t : ℕ} {p q : Point} (bound : (3*((t:ℤ)+1)+1)/2 < ht q) :
    Near (narrowGraph (t+1)) q p ↔ ∃ u, Offer narrowActive (narrowGraph t) u p q := by
  rw [narrow_succ,step,near_union]
  constructor
  · rintro (a|a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ a) bound)
    obtain ⟨u,h|h⟩ := near_free (near_mono (next_subset _ _) a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ h.touch) bound)
    · exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    right
    rw [show addedEdges narrowActive (narrowGraph t) = Free narrowActive (narrowGraph t)
        from narrow_unobstructed t]
    exact near_symm (edge_near (free_iff.mpr ⟨u,p,q,h,rfl⟩))

lemma above_allowed {t : ℕ} {p q : Point} (h : ht p = (3*((t:ℤ)+1)+1)/2)
    (x : p.1 ≤ q.1) (y : p.2 ≤ q.2) (b : p ≠ q) :
    Allowed (narrowGraph t) (mkEdge p q) := by
  constructor
  · intro m
    have r := narrow_bound _ _ _ (near_symm (edge_near m))
    simp only [ne_eq, Prod.ext_iff, ht] at *
    omega
  · rintro ⟨d,m⟩
    rw [edge_diag] at d
    rw [edge_cross] at m
    have r := narrow_bound _ _ _ (edge_near m)
    simp only [ht] at *
    omega

lemma high_axis {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a)) u p q)
    (z : ht q = 3*(a:ℤ)+3) :
    ht p = 3*(a:ℤ)+2 ∧ (q = p+(0,1) ∨ q = p+(1,0)) := by
  have b := narrow_bound _ _ _ o.touch
  obtain ⟨e,s,_⟩ := narrow_phase (2*a) _ _ _ o
  have g := turn_step e o.2.2.1
  have l := flip_axis e o.2.2.1
  simp only [Axial,Adj,ht,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at *
  omega

lemma high_diag {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a+1)) u p q)
    (z : ht q = 3*(a:ℤ)+5) : p = southwest q := by
  have b := narrow_bound _ _ _ o.touch
  have e := (narrow_phase (2*a+1) _ _ _ o).1
  have g := turn_step e o.2.2.1
  simp only [Adj,ht,southwest,Prod.ext_iff] at *
  omega

section

def OddRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a)) (tip a j) u ↔ lamp a j ∧ u = southwest (tip a j)

def AxRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a+1)) (land a j) u ↔
    (lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))

variable {a : ℕ}

lemma OddRow.offer (row : OddRow a) {j : ℤ} (h : lamp a j) {q : Point}
    (dir : q = tip a j+(1,0) ∨ q = tip a j+(0,1)) :
    Offer narrowActive (narrowGraph (2*a)) (southwest (tip a j)) (tip a j) q := by
  refine ⟨tip_active h, near_single.mpr (fun w => by simp only [row j w, h, true_and]), ?_, ?_⟩
  · rcases dir with rfl|rfl <;> simp [Turn,southwest,branchDirs]
  · apply above_allowed
    · simp only [ht,tip]; omega
    all_goals rcases dir with rfl|rfl <;> simp [ne_eq]

lemma OddRow.axis (row : OddRow a) : AxRow a := by
  intro j u
  have top : ht (land a j) = 3*(a:ℤ)+3 := by simp only [land,ht]; omega
  rw [new_high (by omega)]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨z,dir⟩ := high_axis h top
    have touched := h.touch
    rcases dir with d|d
    · have e : u = tip a j := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inl ⟨((row _ _).mp touched).1,rfl⟩
    · have e : u = tip a (j-1) := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inr ⟨((row _ _).mp touched).1,rfl⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,row.offer h (.inr (by simp [land,tip]; omega))⟩
    · exact ⟨_,row.offer h (.inl (by simp [land,tip]; omega))⟩

lemma AxRow.single (row : AxRow a) (j : ℤ) (u : Point) :
    neighbors (narrowGraph (2*a+1)) (land a j) = {u} ↔
    lamp (a+1) j ∧ ((lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))) := by
  have different : tip a j ≠ tip a (j-1) := by
    simp only [ne_eq,tip,Prod.mk.injEq]; omega
  rw [near_single,lamp]
  constructor
  · intro h
    have part := (row j u).mp ((h u).mpr rfl)
    refine ⟨?_,part⟩
    intro same
    have both : lamp a j ∧ lamp a (j-1) := by tauto
    have e := (h _).mp ((row j _).mpr (.inl ⟨both.1,rfl⟩))
    have f := (h _).mp ((row j _).mpr (.inr ⟨both.2,rfl⟩))
    exact different (e.trans f.symm)
  · rintro ⟨one,⟨v,rfl⟩|⟨v,rfl⟩⟩ w
    · rw [row j w]
      have z : ¬lamp a (j-1) := by tauto
      simp only [v,z,true_and,false_and,or_false]
    · rw [row j w]
      have z : ¬lamp a j := by tauto
      simp only [v,z,true_and,false_and,false_or]

lemma AxRow.next (row : AxRow a) : OddRow (a+1) := by
  intro j u
  rw [show 2*(a+1)=2*a+1+1 by omega]
  have top : ht (tip (a+1) j) = 3*(a:ℤ)+5 := by
    simp only [ht,tip]; omega
  have back : southwest (tip (a+1) j) = land a j := by
    simp only [southwest,tip,land,Prod.mk.injEq]; omega
  rw [new_high (by omega),back]
  constructor
  · rintro ⟨w,h⟩
    have e := (high_diag h top).trans back
    subst u
    exact ⟨((row.single _ _).mp h.2.1).1,rfl⟩
  · rintro ⟨h,rfl⟩
    have one : lamp a j ∨ lamp a (j-1) := by rw [lamp] at h; tauto
    have act := land_active one
    have g : Allowed (narrowGraph (2*a+1)) (mkEdge (land a j) (tip (a+1) j)) := by
      apply above_allowed <;> simp only [ht,land,tip,ne_eq,Prod.mk.injEq] <;> omega
    rcases one with o|o
    · refine ⟨tip a j,act,(row.single _ _).mpr ⟨h,.inl ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a j).1,(land a j).2-(tip a j).2) = ((0,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide
    · refine ⟨tip a (j-1),act,(row.single _ _).mpr ⟨h,.inr ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a (j-1)).1,(land a j).2-(tip a (j-1)).2) = ((1,0) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide

theorem odd_row (a : ℕ) : OddRow a := by
  induction a with
  | zero =>
    intro j u
    change Near narrowSeed (tip 0 j) u ↔ _
    rw [near_iff]
    simp only [tip,narrowSeed,mkEdge,mem_singleton,lamp,southwest]
    split_ifs <;> simp only [Prod.ext_iff] <;> omega
  | succ a ih => exact ih.axis.next

theorem axial_row (a : ℕ) : AxRow a := (odd_row a).axis

end


end DyadicTopTwo


namespace Wider70Stock
open OMA.S_oeis_a194697
abbrev Net := DyadicTopTwo.Net
abbrev Near := DyadicTopTwo.Near
abbrev stage := DyadicTopTwo.narrowGraph

def actual : NarrowLastSeven.G
  | 0, _, _ => False
  | n+1, p, q => DyadicTopTwo.Near (DyadicTopTwo.narrowGraph n) p q

theorem actual_succ (n : Nat) (p q : Point) :
    actual (n+1) p q ↔ DyadicTopTwo.Near (DyadicTopTwo.narrowGraph n) p q := Iff.rfl

theorem canon (n : Nat) (e : Edge) (h : e ∈ DyadicTopTwo.narrowGraph n) :
    mkEdge e.1 e.2 = e := by
  induction n with
  | zero =>
    have e' : e = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp h
    subst e
    exact DyadicTopTwo.edge_norm _ _
  | succ n ih =>
    rw [DyadicTopTwo.narrow_succ, step,Finset.mem_union] at h
    rcases h with h|h
    · exact ih h
    · obtain ⟨u,p,q,b,rfl⟩ :=
        DyadicTopTwo.free_iff.mp (DyadicTopTwo.next_subset _ _ h)
      exact DyadicTopTwo.edge_norm _ _

theorem mk_near (n : Nat) (p q : Point) :
    DyadicTopTwo.Near (DyadicTopTwo.narrowGraph n) p q ↔ mkEdge p q ∈ DyadicTopTwo.narrowGraph n := by
  constructor
  · intro h
    rcases DyadicTopTwo.near_iff.mp h with b|b
    · simpa only [← canon n (p,q) b] using b
    · rw [DyadicTopTwo.edge_comm]
      simpa only [← canon n (q,p) b] using b
  · exact DyadicTopTwo.edge_near

theorem same_turn (u p q : Point) :
    NarrowLastSeven.turn u p q ↔ DyadicTopTwo.Turn u p q := by
  unfold NarrowLastSeven.turn DyadicTopTwo.Turn branchDirs
  by_cases x : p.1-u.1=0
  · simp [x,Prod.mk.injEq]
    all_goals tauto
  · by_cases y : p.2-u.2=0
    · simp [x,y,Prod.mk.injEq]
      all_goals tauto
    · simp [x,y,Prod.mk.injEq]

private theorem same_lamp (a : Nat) (j : Int) :
    DyadicTopTwo.lamp a j ↔ NarrowLastSeven.pascal a j = true := by
  induction a generalizing j with
  | zero => simp [DyadicTopTwo.lamp,NarrowLastSeven.pascal]
  | succ a ih =>
    simp only [DyadicTopTwo.lamp,NarrowLastSeven.pascal,ih]
    cases NarrowLastSeven.pascal a j <;> cases NarrowLastSeven.pascal a (j-1) <;> simp

theorem same_single (n : Nat) (p u : Point) :
    NarrowLastSeven.single actual (n+1) p u ↔ neighbors (DyadicTopTwo.narrowGraph n) p = {u} := by
  unfold NarrowLastSeven.single
  simp only [actual_succ]
  exact DyadicTopTwo.near_single.symm

theorem same_free (n : Nat) (u p q : Point) :
    NarrowLastSeven.free actual (n+1) u p q ↔
      DyadicTopTwo.Offer narrowActive (DyadicTopTwo.narrowGraph n) u p q := by
  unfold NarrowLastSeven.free DyadicTopTwo.Offer DyadicTopTwo.Allowed NarrowLastSeven.allowed
  rw [same_single,same_turn]
  simp only [actual_succ,mk_near,narrowActive,decide_eq_true_eq,NarrowLastSeven.active,
    DyadicTopTwo.edge_diag,DyadicTopTwo.edge_cross,and_assoc]

theorem actual_flow : NarrowLastSeven.Flow actual := by
  constructor
  · intro t p q H
    cases t
    · exact False.elim H
    · exact DyadicTopTwo.near_symm H
  · intro t p u H
    cases t with
    | zero => exact False.elim H
    | succ t =>
      exact DyadicTopTwo.narrow_bound t p u H
  · intro t u p q ht H
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    have H' := (same_free (n+1) u p q).mp H
    rw [DyadicTopTwo.narrow_succ] at H'
    obtain ⟨w,z⟩ := (DyadicTopTwo.narrow_phase n).incoming H'
    exact ⟨_,(same_free n _ _ _).mpr z⟩
  · intro t u p q ht H
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    have H' := (same_free (n+1) u p q).mp H
    rw [DyadicTopTwo.narrow_succ] at H'
    rintro ⟨w,z⟩
    exact (DyadicTopTwo.narrow_phase n).fresh H' w z
  · intro t p q ht
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    change DyadicTopTwo.Near (DyadicTopTwo.narrowGraph (n+1)) p q ↔ _
    have clear : addedEdges narrowActive (DyadicTopTwo.narrowGraph n) =
        DyadicTopTwo.Free narrowActive (DyadicTopTwo.narrowGraph n) := DyadicTopTwo.narrow_unobstructed n
    rw [DyadicTopTwo.narrow_succ,step,DyadicTopTwo.near_union,clear]
    constructor
    · rintro (h|h)
      · exact .inl h
      · obtain ⟨u,b|b⟩ := DyadicTopTwo.near_free h
        · exact .inr (.inl ⟨_,(same_free n _ _ _).mpr b⟩)
        · exact .inr (.inr ⟨_,(same_free n _ _ _).mpr b⟩)
    · rintro (h|⟨u,h⟩|⟨u,h⟩)
      · exact .inl h
      · exact .inr (DyadicTopTwo.edge_near
          (DyadicTopTwo.free_iff.mpr ⟨_,_,_,(same_free n _ _ _).mp h,rfl⟩))
      · exact .inr (DyadicTopTwo.near_symm (DyadicTopTwo.edge_near
          (DyadicTopTwo.free_iff.mpr ⟨_,_,_,(same_free n _ _ _).mp h,rfl⟩)))
  · intro a j u
    change DyadicTopTwo.Near (DyadicTopTwo.narrowGraph (2*a)) (NarrowLastSeven.oddTip a j) u ↔ _
    have eq : NarrowLastSeven.oddTip (a:Int) j = DyadicTopTwo.tip a j := rfl
    rw [eq,DyadicTopTwo.odd_row a j u,same_lamp]
    rfl
  · intro a j u
    change DyadicTopTwo.Near (DyadicTopTwo.narrowGraph (2*a+1)) (NarrowLastSeven.evenTip (a+1) j) u ↔ _
    have e0 : NarrowLastSeven.evenTip ((a:Int)+1) j = DyadicTopTwo.land a j := by
      exact Prod.ext rfl (by change 2*((a:Int)+1)-j=2*(a:Int)+2-j; omega)
    have e1 : NarrowLastSeven.south (DyadicTopTwo.land a j) = DyadicTopTwo.tip a j := by
      exact Prod.ext rfl (by change 2*(a:Int)+2-j-1=2*(a:Int)+1-j; omega)
    have e2 : NarrowLastSeven.west (DyadicTopTwo.land a j) = DyadicTopTwo.tip a (j-1) := by
      exact Prod.ext (by change (a:Int)+1+j-1=(a:Int)+1+(j-1); omega)
        (by change 2*(a:Int)+2-j=2*(a:Int)+1-(j-1); omega)
    rw [e0,DyadicTopTwo.axial_row a j u,same_lamp,same_lamp,e1,e2]

theorem actual_phase : NarrowLastSeven.PhaseRows actual := by
  refine ⟨actual_flow,?_,?_,?_,?_,?_⟩
  · intro a u p q H
    have b := (same_free (2*a) _ _ _).mp H
    obtain ⟨adj,orient,col⟩ := DyadicTopTwo.narrow_phase (2*a) _ _ _ b
    have nextAdj := DyadicTopTwo.turn_step adj b.2.2.1
    have flip := DyadicTopTwo.flip_axis adj b.2.2.1
    have g : DyadicTopTwo.Axial q p := flip.mpr (fun h => by have := orient.mp h; omega)
    unfold DyadicTopTwo.Axial at g
    simp only [DyadicTopTwo.Adj,ne_eq,Prod.ext_iff,NarrowLastSeven.axisMove] at nextAdj ⊢
    omega
  · intro a u p q H
    have b := (same_free (2*a+1) _ _ _).mp H
    obtain ⟨adj,orient,col⟩ := DyadicTopTwo.narrow_phase (2*a+1) _ _ _ b
    have nextAdj := DyadicTopTwo.turn_step adj b.2.2.1
    have flip := DyadicTopTwo.flip_axis adj b.2.2.1
    have g : ¬DyadicTopTwo.Axial q p :=
      fun h => flip.mp h (orient.mpr (by omega))
    unfold DyadicTopTwo.Axial at g
    simp only [DyadicTopTwo.Adj,ne_eq,Prod.ext_iff,NarrowLastSeven.diagMove] at nextAdj ⊢
    omega
  · intro a u p q H
    have b := (same_free (2*a+1) _ _ _).mp H
    have c := (DyadicTopTwo.narrow_phase (2*a+1) _ _ _ b).2.2
    rw [NarrowLastSeven.ceiling_even]
    simp only [NarrowLastSeven.height,DyadicTopTwo.ht,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at c ⊢
    omega
  · intro a u p q H
    have b := (same_free (2*a) _ _ _).mp H
    have c := (DyadicTopTwo.narrow_phase (2*a) _ _ _ b).2.2
    rw [NarrowLastSeven.ceiling_odd]
    simp only [NarrowLastSeven.height,DyadicTopTwo.ht,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at c ⊢
    omega
  · rintro p z ⟨u,H⟩
    change DyadicTopTwo.Near narrowSeed p u at H
    have d := DyadicTopTwo.near_iff.mp H
    simp [narrowSeed,mkEdge] at d
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [NarrowLastSeven.height] at z

end Wider70Stock

end

section

/-!
# A194443 — D-toothpicks in the narrow triangle

Omar E. Pol's conjectures give the number of new segments in the thirteen
generations surrounding each power of two. A194442 counts the cumulative
structure. A194443 starts with zero segments at stage zero.

The seed is the forward diagonal from (0,0) to (1,1). The boundary convention
is reconstructed from Pol's stage-32 and stage-64 drawings. The active wedge
about the diagonal satisfies x ≤ 2y and y ≤ 2x. Its initial backward endpoint stays fixed.
A branch from a boundary point may end outside the active wedge. Such a tip
cannot branch farther. Exposed eligible tips use the simultaneous 135-degree
branching and non-crossing rules of A194270. The edge representation and
intersection tests are shared with the registered model in upstream PR #53783.

Sources: https://oeis.org/A194443 and https://oeis.org/A194442
Growth rules: https://oeis.org/A194270
Stage illustrations: http://www.polprimos.com/imagenespub/poltp064.jpg
and http://www.polprimos.com/imagenespub/poltp066.jpg.
-- Credit: @sturdy4days
-/

namespace OMA.S_oeis_a194443

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidates from exposed endpoints in the active part of the narrow wedge.
The backward end of the initial diagonal stays fixed. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 ∧ v ≠ (0, 0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- The initial forward diagonal of the narrow triangle. -/
def seed : Finset Edge := { mkEdge (0,0) (1,1) }

/-- The accumulated structure after the given number of stages. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => seed
  | n + 2 => step (structureAt (n + 1))

/-- The number of segments added at a stage, with OEIS offset zero. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => seed.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card


end OMA.S_oeis_a194443

end

section

-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- Staircase comparison motivated by notes 2426604 and 2426689.
-- Common geometric arguments also occur in my other R1 files.
/-
The last row of a dyadic block has only leading-line tips, provided
there are no deep middle exceptions. Tips on either side lower to fresh
tips of the previous block by the staircase comparison. The parity of
the final step and the leading-line calculation exclude the two nearest
layers of the middle. At the two smallest scales the first three shots
suffice to exclude the middle altogether.
-/

open OMA.S_oeis_a194443
namespace NarrowLast

-- An oriented presentation of the undirected edges.
def Active (p : Point) : Prop :=
  p ≠ (0, 0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1

def Turn (u v w : Point) : Prop :=
  ∃ d ∈ branchDirs (v.1-u.1, v.2-u.2), w = (v.1+d.1, v.2+d.2)

def Proposes (S : Finset Edge) (v w : Point) : Prop :=
  Active v ∧ ∃ u, neighbors S v = {u} ∧ Turn u v w

lemma edgeCases (u v : Point) : mkEdge u v = (u,v) ∨ mkEdge u v = (v,u) := by
  unfold mkEdge
  split <;> simp

lemma nbr_iff {S : Finset Edge} {p q : Point} :
    q ∈ neighbors S p ↔ (p,q) ∈ S ∨ (q,p) ∈ S := by
  simp only [neighbors, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨hm, (ha | hb)⟩, h⟩
    · change a = p at ha
      subst a
      simp at h
      subst b
      exact .inl hm
    · change b = p at hb
      subst b
      by_cases hx : a = p
      · subst a
        simp at h
        subst q
        exact .inl hm
      · simp [hx] at h
        subst a
        exact .inr hm
  · rintro (h|h)
    · exact ⟨(p,q), ⟨h, .inl rfl⟩, by simp⟩
    · exact ⟨(q,p), ⟨h, .inr rfl⟩, by by_cases hq : q = p <;> simp [hq]⟩

lemma nbr_mk {S : Finset Edge} {p q : Point} (he : mkEdge p q ∈ S) :
    q ∈ neighbors S p ∧ p ∈ neighbors S q := by
  rw [nbr_iff, nbr_iff]
  rcases edgeCases p q with h|h <;> rw [h] at he <;> tauto

lemma touches {p q v w : Point}
    (h : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) :
    (p = v ∧ q = w) ∨ (p = w ∧ q = v) := by
  rcases edgeCases v w with he|he <;> rw [he] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

lemma raw_iff {S : Finset Edge} {e : Edge} :
    e ∈ rawCandidates S ↔ ∃ v w, e = mkEdge v w ∧ Proposes S v w := by
  simp only [rawCandidates, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, -, h⟩
    split at h
    next hh =>
      obtain ⟨hc, ha⟩ := hh
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      simp only [hu, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
        Finset.mem_image, List.mem_toFinset] at h
      obtain ⟨d, hd, he⟩ := h
      exact ⟨v, _, he.symm, ha, u, hu, d, hd, rfl⟩
    next => simp at h
  · rintro ⟨v, w, rfl, ha, u, hu, d, hd, rfl⟩
    have hv : v ∈ vertices S := by
      have hm : u ∈ neighbors S v := by rw [hu]; simp
      rw [vertices, Finset.mem_biUnion]
      rcases nbr_iff.mp hm with h|h
      · exact ⟨(v,u), h, by simp⟩
      · exact ⟨(u,v), h, by simp⟩
    refine ⟨v, hv, ?_⟩
    unfold Active at ha
    rw [if_pos (And.intro (Finset.card_eq_one.mpr ⟨_, hu⟩) ha)]
    refine Finset.mem_biUnion.mpr ⟨u, by rw [hu]; simp, ?_⟩
    exact Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, rfl⟩

lemma raw_of_added {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) :
    e ∈ rawCandidates S :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

lemma add_good {S : Finset Edge} {e : Edge} (hr : e ∈ rawCandidates S)
    (h₀ : e ∉ S) (h₁ : isDiag e = true → oppDiag e ∉ S)
    (h₂ : isDiag e = true → oppDiag e ∉ rawCandidates S) : e ∈ addedEdges S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, h₀, ?_⟩, ?_⟩
  · exact fun h => h₁ h.1 h.2
  · exact fun h => h₂ h.1 (Finset.mem_filter.mp h.2).1

lemma stage_mono : Monotone structureAt := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Finset.empty_subset _
  | succ n => exact Finset.subset_union_left

def DStep (u v : Point) : Prop :=
  (v.1 = u.1+1 ∨ v.1 = u.1-1) ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)

def AStep (u v : Point) : Prop :=
  (v.1 = u.1 ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)) ∨
  (v.2 = u.2 ∧ (v.1 = u.1+1 ∨ v.1 = u.1-1))

-- A path ending in a diagonal has odd length, one ending on an axis
-- even length. Each lost unit of forward speed costs at least two in x+y.
def AtTime (n : ℕ) (u v : Point) : Prop :=
  (DStep u v ∧ ∃ t : ℤ, 2*t+1 ≤ n ∧ v.1 ≤ 2*t+1 ∧ v.2 ≤ 2*t+1 ∧
    (v.1+v.2 = 3*t+2 ∨ v.1+v.2 ≤ 3*t)) ∨
  (AStep u v ∧ ∃ t : ℤ, 2*t ≤ n ∧ v.1 ≤ 2*t ∧ v.2 ≤ 2*t ∧
    (v.1+v.2 = 3*t ∨ v.1+v.2 ≤ 3*t-2))

lemma at_mono {n : ℕ} {u v : Point} (h : AtTime n u v) : AtTime (n+1) u v := by
  rcases h with ⟨d,t,ht,hv⟩|⟨a,t,ht,hv⟩
  · exact .inl ⟨d,t,by omega,hv⟩
  · exact .inr ⟨a,t,by omega,hv⟩

lemma bounds {n : ℕ} {u v : Point} (h : AtTime n u v) :
    v.1 ≤ n ∧ v.2 ≤ n ∧ 2*(v.1+v.2) ≤ 3*(n:ℤ)+1 := by
  rcases h with ⟨_,t,ht,hx,hy,hs⟩|⟨_,t,ht,hx,hy,hs⟩ <;> omega

lemma diagonal_turn {u v w : Point} (hd : DStep u v) (h : Turn u v w) :
    AStep v w := by
  obtain ⟨d, hd', rfl⟩ := h
  unfold DStep at hd
  have h₁ : v.1-u.1 ≠ 0 := by omega
  have h₂ : v.2-u.2 ≠ 0 := by omega
  simp [branchDirs, h₁, h₂] at hd'
  rcases hd' with rfl|rfl <;> simp only [AStep] <;> omega

lemma axial_turn {u v w : Point} (ha : AStep u v) (h : Turn u v w) :
    DStep v w := by
  obtain ⟨d, hd, rfl⟩ := h
  rcases ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · simp [branchDirs, hx] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega
  · have h₁ : v.1-u.1 ≠ 0 := by omega
    simp [branchDirs, h₁, hy] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega

lemma at_next {n : ℕ} {u v w : Point} (ht : AtTime n u v) (h : Turn u v w) :
    AtTime (n+1) v w := by
  rcases ht with ⟨d,t,h₁,h₂,h₃,h₄⟩|⟨a,t,h₁,h₂,h₃,h₄⟩
  · have H := diagonal_turn d h
    refine .inr ⟨H,t+1,?_⟩
    unfold AStep at H
    omega
  · have H := axial_turn a h
    refine .inl ⟨H,t,?_⟩
    unfold DStep at H
    omega

lemma startTime : AtTime 1 (0,0) (1,1) := by
  exact .inl ⟨by unfold DStep; decide, 0, by norm_num⟩

lemma tip_time {p q : Point} (hp : p ≠ (0,0)) (n : ℕ)
    (h : neighbors (structureAt n) p = {q}) : AtTime n q p := by
  have hm : q ∈ neighbors (structureAt n) p := by rw [h]; simp
  induction n using Nat.twoStepInduction generalizing p q with
  | zero => simp [nbr_iff, structureAt] at hm
  | one =>
    simp [nbr_iff, structureAt, seed, mkEdge, ptLe, hp] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact startTime
  | more n _ ih =>
    by_cases hq : q ∈ neighbors (structureAt (n+1)) p
    · have he : neighbors (structureAt (n+1)) p = {q} := by
        refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hq)
        intro z hz
        rw [← h, nbr_iff]
        exact (nbr_iff.mp hz).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀)
      exact at_mono (ih hp he hq)
    · have hn : (p,q) ∈ addedEdges (structureAt (n+1)) ∨
          (q,p) ∈ addedEdges (structureAt (n+1)) := by
        rw [nbr_iff] at hq hm
        rw [structureAt,step,Finset.mem_union,Finset.mem_union] at hm
        tauto
      have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
          Proposes (structureAt (n+1)) v w := by
        rcases hn with he|he
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inl hmk,hp'⟩
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inr hmk,hp'⟩
      obtain ⟨v,w,hvw,ha,u,hu,ht⟩ := hex
      have u_mem : u ∈ neighbors (structureAt (n+1)) v := by rw [hu]; simp
      rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have um : u ∈ neighbors (structureAt (n+2)) p :=
          nbr_iff.mpr ((nbr_iff.mp u_mem).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀))
        rw [h, Finset.mem_singleton] at um
        exact (hq (um ▸ u_mem)).elim
      · exact at_next (ih ha.1 hu u_mem) ht

-- All edges have a source in the wedge and a finite directed history.
def Origin (n : ℕ) (u v : Point) : Prop :=
  (Active u ∨ (u = (0,0) ∧ v = (1,1))) ∧ u.1 < n ∧ u.2 < n ∧
  2*(u.1+u.2) ≤ 3*(n:ℤ)-2 ∧ AtTime n u v

lemma propose_time {n : ℕ} {u v : Point} (h : Proposes (structureAt n) u v) :
    Origin (n+1) u v := by
  obtain ⟨ha,w,hw,ht⟩ := h
  have hc := tip_time ha.1 n hw
  have hb := bounds hc
  exact ⟨.inl ha, by omega, by omega, by omega, at_next hc ht⟩

lemma origin_of_mem (n : ℕ) {e : Edge} (he : e ∈ structureAt n) :
    ∃ u v, e = mkEdge u v ∧ Origin n u v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    have he' : e = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    exact ⟨_,_,he', .inr ⟨rfl,rfl⟩, by norm_num, by norm_num, by norm_num, startTime⟩
  | more n _ ih =>
    rw [structureAt,step,Finset.mem_union] at he
    rcases he with he|he
    · obtain ⟨u,v,h₀,h₁,h₂,h₃,h₄,ht⟩ := ih he
      exact ⟨u,v,h₀,h₁,by omega,by omega,by omega,at_mono ht⟩
    · obtain ⟨u,v,he',hc⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨u,v,he',propose_time hc⟩

lemma nbr_origin {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    Origin n p q ∨ Origin n q p := by
  rcases nbr_iff.mp h with he|he
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inl h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inr h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv

lemma point_bound {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 := by
  rcases nbr_origin h with h'|h'
  · have := h'.2.2.2.1
    omega
  · exact (bounds h'.2.2.2.2).2.2

def front (t : ℕ) (i : ℤ) : Point := (t+i, 2*(t:ℤ)-i)

def apex (t : ℕ) (i : ℤ) : Point := (t+i+1, 2*(t:ℤ)-i+1)

-- At time zero use a virtual exposed seed.
def Hot (t : ℕ) (i : ℤ) : Prop :=
  if t = 0 then i = 0
  else Active (front t i) ∧ (neighbors (structureAt (2*t)) (front t i)).card = 1

lemma hot_bounds {t : ℕ} {i : ℤ} (h : Hot t i) : 0 ≤ i ∧ i ≤ (t:ℤ) := by
  unfold Hot at h
  split at h
  · omega
  · simp only [Active, front] at h
    omega

lemma hot_apex {t : ℕ} {i : ℤ} (h : Hot t i) : Active (apex t i) := by
  have := hot_bounds h
  simp only [Active,apex,Ne,Prod.mk.injEq]
  omega

lemma far_proposal {p q : Point} {n : ℕ} (hn : n ≠ 0)
    (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (h : q ∈ neighbors (structureAt (n+1)) p) :
    Proposes (structureAt n) q p := by
  have h₀ : q ∉ neighbors (structureAt n) p := fun hm => by
    have := point_bound hm
    omega
  have he : (p,q) ∈ addedEdges (structureAt n) ∨ (q,p) ∈ addedEdges (structureAt n) := by
    rw [nbr_iff] at h h₀
    have hn' : structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
      cases n with
      | zero => contradiction
      | succ n => rfl
    rw [hn', Finset.mem_union, Finset.mem_union] at h
    tauto
  have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
      Proposes (structureAt n) v w := by
    rcases he with he|he
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inl hmk,hp⟩
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inr hmk,hp⟩
  obtain ⟨v,w,hvw,ha⟩ := hex
  rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := (propose_time ha).2.2.2.1
    omega
  · exact ha

lemma front_in {p q : Point} {t : ℕ} (hs : p.1 + p.2 = 3*(t:ℤ))
    (h : q ∈ neighbors (structureAt (2*t)) p) :
    (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1) := by
  rcases nbr_origin h with ⟨_,_,_,hu,_⟩|⟨_,_,_,hv,ht⟩
  · omega
  · rcases ht with ⟨_,r,hr,_,_,hd⟩|⟨ha,_⟩
    · omega
    · unfold AStep at ha
      omega

lemma front_turn {p q : Point}
    (h : (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1)) :
    Turn q p (p.1+1,p.2+1) := by
  refine ⟨(1,1),?_,rfl⟩
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [branchDirs,hx,hy]

lemma hot_proposal {t : ℕ} {i : ℤ} (ht : t ≠ 0) (h : Hot t i) :
    Proposes (structureAt (2*t)) (front t i) (apex t i) := by
  rw [Hot, if_neg ht] at h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h.2
  have hm : u ∈ neighbors (structureAt (2*t)) (front t i) := by rw [hu]; simp
  exact ⟨h.1, u, hu, front_turn (front_in (by simp only [front]; omega) hm)⟩

lemma off_front {n : ℕ} {p q : Point} (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) :
    mkEdge q p ∉ structureAt n := by
  intro he
  have := point_bound (nbr_mk he).2
  omega

lemma no_cross_far {n : ℕ} {p q : Point}
    (hp : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (hq : 3*(n:ℤ)+1 < 2*(q.1+q.2)) :
    mkEdge p q ∉ rawCandidates (structureAt n) := by
  intro he
  obtain ⟨v,w,he',h⟩ := raw_iff.mp he
  have hs := (propose_time h).2.2.2.1
  have h' : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w := by
    rw [← he']
    rcases edgeCases p q with h₀|h₀ <;> simp [h₀]
  rcases touches h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

lemma newly {n : ℕ} {e : Edge} (hn : n ≠ 0) (h : e ∈ addedEdges (structureAt n)) :
    e ∈ structureAt (n+1) := by
  cases n with
  | zero => contradiction
  | succ n => exact Finset.mem_union_right _ h

lemma opp_ne (x y : ℤ) :
    oppDiag (mkEdge (x,y) (x+1,y+1)) = mkEdge (x,y+1) (x+1,y) := by
  have hm : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by
    simp [mkEdge,ptLe]
  rw [hm]
  rfl

lemma hot_edge {t : ℕ} {i : ℤ} (h : Hot t i) :
    mkEdge (front t i) (apex t i) ∈ structureAt (2*t+1) := by
  by_cases ht : t = 0
  · simp [Hot,ht] at h
    subst t i
    exact Finset.mem_singleton_self _
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hot_proposal ht h⟩)
  · apply off_front
    simp only [apex]
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply off_front
    dsimp
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply no_cross_far <;> dsimp <;> omega

lemma odd_front {t : ℕ} {p q : Point} (hs : p.1+p.2 = 3*(t:ℤ)+2)
    (h : q ∈ neighbors (structureAt (2*t+1)) p) :
    ∃ i, p = apex t i ∧ q = front t i ∧ Hot t i := by
  by_cases ht : t = 0
  · subst t
    simp [nbr_iff, structureAt,seed,mkEdge,ptLe] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num at hs
    · exact ⟨0,by norm_num [apex],by norm_num [front],by simp [Hot]⟩
  have ha := far_proposal (n:=2*t) (by omega) (by omega) h
  have ⟨_,_,_,hq,htime⟩ := propose_time ha
  have hd : p.1 = q.1+1 ∧ p.2 = q.2+1 := by
    rcases htime with ⟨hD,_⟩|⟨hA,_⟩
    · unfold DStep at hD
      omega
    · unfold AStep at hA
      omega
  have he : q = front t (q.1 - t) := by ext <;> simp only [front] <;> omega
  refine ⟨q.1-t, by ext <;> simp only [apex] <;> omega, he, ?_⟩
  rw [Hot, if_neg ht, ← he]
  obtain ⟨ha', u, hu, -⟩ := ha
  exact ⟨ha',Finset.card_eq_one.mpr ⟨_,hu⟩⟩

lemma apex_neighbors {t : ℕ} {i : ℤ} (h : Hot t i) :
    neighbors (structureAt (2*t+1)) (apex t i) = {front t i} := by
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (nbr_mk (hot_edge h)).2)
  intro q hq
  obtain ⟨j, hj, rfl, _⟩ := odd_front (by simp only [apex]; omega) hq
  have : i = j := by
    simp only [apex,Prod.mk.injEq] at hj
    omega
  simp [this]

lemma apex_sends {t : ℕ} {i : ℤ} {p : Point} (h : Hot t i)
    (ht : p = ((apex t i).1+1, (apex t i).2) ∨ p = ((apex t i).1, (apex t i).2+1)) :
    apex t i ∈ neighbors (structureAt (2*(t+1))) p := by
  have hr : Proposes (structureAt (2*t+1)) (apex t i) p := by
    refine ⟨hot_apex h, front t i, apex_neighbors h, ?_⟩
    rcases ht with rfl|rfl
    · exact ⟨(1,0), by simp [branchDirs,apex,front],by simp⟩
    · exact ⟨(0,1), by simp [branchDirs,apex,front],by simp⟩
  have hfalse : isDiag (mkEdge (apex t i) p) ≠ true := by
    rcases edgeCases (apex t i) p with h'|h' <;>
      rw [h'] <;> rcases ht with rfl|rfl <;> simp [isDiag]
  rw [show 2*(t+1) = 2*t+1+1 by omega]
  apply (nbr_mk (p:=apex t i) (q:=p) ?_).2
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hr⟩) _ (fun hd => (hfalse hd).elim)
    (fun hd => (hfalse hd).elim)
  apply off_front
  rcases ht with rfl|rfl <;> simp only [apex] <;> omega

lemma even_front (t : ℕ) (i : ℤ) (q : Point) :
    q ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) ↔
      (q = apex t (i-1) ∧ Hot t (i-1)) ∨ (q = apex t i ∧ Hot t i) := by
  constructor
  · intro h
    have hp := front_in (by simp only [front]; omega) h
    have hh : q ∈ neighbors (structureAt (2*t+1+1)) (front (t+1) i) := by
      rwa [show 2*t+1+1 = 2*(t+1) by omega]
    have hc := far_proposal (n:=2*t+1) (by omega) (by simp only [front]; omega) hh
    obtain ⟨_, u, hu, -⟩ := hc
    have hm : u ∈ neighbors (structureAt (2*t+1)) q := by rw [hu]; simp
    have hq : q.1+q.2 = 3*(t:ℤ)+2 := by
      simp only [front] at hp
      omega
    obtain ⟨j, rfl, _, hj⟩ := odd_front hq hm
    simp only [apex, front] at hp
    rcases hp with hp|hp
    · have he : j = i-1 := by omega
      exact .inl ⟨by rw [he], he ▸ hj⟩
    · have he : j = i := by omega
      exact .inr ⟨by rw [he], he ▸ hj⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact apex_sends h (.inl (by ext <;> simp only [apex,front] <;> omega))
    · exact apex_sends h (.inr (by ext <;> simp only [apex,front] <;> omega))

lemma apex_ne (t : ℕ) (i : ℤ) : apex t (i-1) ≠ apex t i := by
  simp only [Ne,apex,Prod.mk.injEq]
  omega

lemma west {t : ℕ} {i : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t (i-1)} := by
  ext q
  simp [even_front,hl,hr]

lemma south {t : ℕ} {i : ℤ} (hl : ¬Hot t (i-1)) (hr : Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t i} := by
  ext q
  simp [even_front,hl,hr]

lemma hot_succ (t : ℕ) (i : ℤ) : Hot (t+1) i ↔ (Hot t (i-1) ↔ ¬Hot t i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
    constructor
    · intro hl hr
      have he : apex t (i-1) ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inl ⟨rfl, hl⟩)
      have hn : apex t i ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inr ⟨rfl, hr⟩)
      rw [hu, Finset.mem_singleton] at he hn
      exact apex_ne t i (he.trans hn.symm)
    · intro hr
      have hm : u ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) := by rw [hu]; simp
      simp [even_front,hr] at hm
      exact hm.2
  · intro hx
    by_cases hr : Hot t i
    · have hl : ¬ Hot t (i-1) := fun h => hx.mp h hr
      have := hot_bounds hr
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,south hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega
    · have hl := hx.mpr hr
      have := hot_bounds hl
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,west hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega

-- Two applications of Pascal's recurrence cancel the middle term.
lemma hot_two (t : ℕ) (i : ℤ) : Hot (t+2) i ↔ (Hot t (i-2) ↔ ¬ Hot t i) := by
  rw [hot_succ,hot_succ,hot_succ,show i-1-1 = i-2 by omega]
  tauto

lemma hot_double (t : ℕ) (i : ℤ) : Hot (2*t) (2*i) ↔ Hot t i := by
  induction t generalizing i with
  | zero => simp [Hot]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i-2 = 2*(i-1) by omega,
      ih,ih, hot_succ]

lemma cold_odd (t : ℕ) (i : ℤ) : ¬ Hot (2*t) (2*i+1) := by
  induction t generalizing i with
  | zero =>
    simp only [Hot, mul_zero, if_true]
    omega
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i+1-2 = 2*(i-1)+1 by omega]
    simp [ih]

lemma hot_odd_odd (t : ℕ) (i : ℤ) : Hot (2*t+1) (2*i+1) ↔ Hot t i := by
  rw [hot_succ,show 2*i+1-1 = 2*i by omega,hot_double]
  simp [cold_odd]

lemma hot_left (t : ℕ) : Hot t 0 := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (0-1) := fun h => by have := hot_bounds h; omega
    rw [hot_succ]
    tauto

lemma hot_right (t : ℕ) : Hot t t := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (↑(t+1:ℕ)) := fun h => by have := hot_bounds h; omega
    rw [hot_succ,show (↑(t+1:ℕ):ℤ)-1 = t by omega]
    simp only [hc,ih,not_false_eq_true]

-- The other diagonal starts one unit behind the leading line.
-- It cannot be proposed there, by the two-unit gap for axial steps.
lemma no_opposite (t : ℕ) (x y : ℤ) (hs : x+y+1 = 3*(t:ℤ)) :
    mkEdge (x,y) (x+1,y+1) ∉ rawCandidates (structureAt (2*t)) := by
  intro h
  obtain ⟨v,w,hvw,hp⟩ := raw_iff.mp h
  have hh : ((x,y),(x+1,y+1)) = mkEdge v w := by
    have : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by simp [mkEdge,ptLe]
    exact this.symm.trans hvw
  rcases touches (.inl hh) with ⟨hv,hw⟩|⟨hw,hv⟩
  · subst v w
    obtain ⟨ha,u,hu,ht⟩ := hp
    rcases tip_time ha.1 _ hu with ⟨hd,_⟩|⟨_,r,hr,_,_,h₀⟩
    · have := diagonal_turn hd ht
      simp only [AStep] at this
      omega
    · dsimp at h₀
      omega
  · subst v
    have := (propose_time hp).2.2.2.1
    dsimp at this
    omega

lemma slash_birth {t : ℕ} {x y : ℤ} (ht : t ≠ 0) (hs : x+y+1 = 3*(t:ℤ))
    (hp : Proposes (structureAt (2*t)) (x,y+1) (x+1,y) ∨
        Proposes (structureAt (2*t)) (x+1,y) (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*t+1) \ structureAt (2*t) := by
  have h₀ : ((x,y+1),(x+1,y)) ∉ structureAt (2*t) := by
    intro h
    have hm : (x+1,y) ∈ neighbors (structureAt (2*t)) (x,y+1) := nbr_iff.mpr (.inl h)
    have := front_in (by dsimp; omega) hm
    dsimp at this
    omega
  refine Finset.mem_sdiff.mpr ⟨newly (by omega) (add_good ?_ h₀ ?_ ?_), h₀⟩
  · apply raw_iff.mpr
    rcases hp with hp|hp
    · exact ⟨_,_,by simp [mkEdge,ptLe], hp⟩
    · exact ⟨_,_,by simp [mkEdge,ptLe], hp⟩
  · intro _
    change mkEdge (x,y) (x+1,y+1) ∉ structureAt (2*t)
    apply off_front
    dsimp
    omega
  · exact fun _ => no_opposite t x y hs

lemma hot_active {t : ℕ} {i : ℤ} (h : Hot (t+1) i) : Active (front (t+1) i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)] at h
  exact h.1

-- A unique arrival from the west gives the southeast diagonal.
lemma fire_west {t : ℕ} {i x y : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i)
    (h : front (t+1) i = (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*(t+1)+1) \ structureAt (2*(t+1)) := by
  have he := west hl hr
  have ha := hot_active ((hot_succ t i).mpr (by tauto))
  rw [h] at he ha
  simp only [front,Prod.mk.injEq] at h
  apply slash_birth (Nat.succ_ne_zero _) (by omega)
  refine .inl ⟨ha,_,he,(1,-1),?_,by ext <;> simp⟩
  have hx : x - (apex t (i-1)).1 = 1 := by simp only [apex]; omega
  have hy : y+1 - (apex t (i-1)).2 = 0 := by simp only [apex]; omega
  simp [branchDirs, hx, hy]

def liftP (a : ℕ) (p : Point) : Point := (p.1+a,p.2+2*(a:ℤ))

lemma lift_inj (a : ℕ) : Function.Injective (liftP a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [liftP] using h

lemma lift_surj (a : ℕ) : Function.Surjective (liftP a) := by
  intro p
  exact ⟨(p.1-a,p.2-2*(a:ℤ)),by ext <;> simp [liftP]⟩

def sl (p : Point) : ℤ := p.1-2*p.2

def Tip (n : ℕ) (p q : Point) : Prop :=
  Active p ∧ neighbors (structureAt n) p = {q}

def Row (a h : ℕ) : Prop := ∀ t : ℕ, t < h → Hot (a+t) t

lemma local_row (h : ℕ) : Row 0 h := by
  intro t _
  simpa using hot_right t

lemma dyadic_row (k : ℕ) : Row (2^k) (2^k) := by
  induction k with
  | zero =>
    intro t ht
    rw [pow_zero] at ht
    have : t = 0 := by omega
    subst t
    simpa using hot_left 1
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht ⊢
    have hw := ih (t/2) (by omega)
    by_cases he : t%2 = 0
    · rw [show 2^k*2+t = 2*(2^k+t/2) by omega,show (t:ℤ) = 2*↑(t/2:ℕ) by omega]
      exact (hot_double _ _).mpr hw
    · rw [show 2^k*2+t = 2*(2^k+t/2)+1 by omega,show (t:ℤ) = 2*↑(t/2:ℕ)+1 by omega]
      exact (hot_odd_odd _ _).mpr hw

lemma wall_front (a t : ℕ) :
    liftP a (2*(t:ℤ),t) = front (a+t) t := by
  ext <;> simp only [liftP,front] <;> omega

lemma wall_apex (a t : ℕ) :
    liftP a (2*(t:ℤ)+1,(t:ℤ)+1) = apex (a+t) t := by
  ext <;> simp only [liftP,apex] <;> omega

lemma wall_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    Hot (a+t-1) ((t:ℤ)-1) ∧ ¬Hot (a+t-1) t := by
  have hw := hr (t-1) (by omega)
  rw [show a+(t-1) = a+t-1 by omega, show (↑(t-1:ℕ):ℤ) = t-1 by omega] at hw
  have hx := hr t hm
  rw [show a+t = (a+t-1)+1 by omega,hot_succ] at hx
  exact ⟨hw,hx.mp hw⟩

lemma wall_neighbor {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    neighbors (structureAt (2*(a+t))) (liftP a (2*(t:ℤ),t)) =
      {liftP a (2*(t:ℤ)-1,t)} := by
  have ⟨hl,hx⟩ := wall_west hr t ht hm
  have he := west hl hx
  rw [show a+t-1+1 = a+t by omega] at he
  rw [wall_front,he]
  congr 1
  ext <;> simp only [apex,liftP] <;> omega

lemma lower_time {n : ℕ} {p q : Point} (h : Tip n p q) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 :=
  point_bound (q:=q) (by rw [h.2]; simp)

lemma nbr_le {n m : ℕ} {p q : Point} (hn : n ≤ m) (hm : q ∈ neighbors (structureAt n) p) :
    q ∈ neighbors (structureAt m) p :=
  nbr_iff.mpr ((nbr_iff.mp hm).imp (fun h => stage_mono hn h) (fun h => stage_mono hn h))

lemma spent {n m : ℕ} {p q z : Point} (h : Tip n p q)
    (h₁ : (neighbors (structureAt m) p).card = 1)
    (hz : z ∈ neighbors (structureAt (m+1)) p)
    (hs : 3*(m:ℤ)+1 < 2*(z.1+z.2)) : n ≤ m := by
  by_contra! hlt
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h₁
  have hm : u ∈ neighbors (structureAt m) p := by rw [hu]; simp
  have hp := nbr_le (show m ≤ n by omega) hm
  have hq := nbr_le (show m+1 ≤ n by omega) hz
  rw [h.2, Finset.mem_singleton] at hp hq
  have hh := point_bound (p:=u) (q:=p) (n:=m) (nbr_iff.mpr (nbr_iff.mp hm).symm)
  subst u z
  omega

lemma front_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hm : m ≠ 0) (hp : Tip n (front m i) q) : n = 2*m := by
  have hr := (nbr_mk (hot_edge hh)).1
  have hs := lower_time hp
  rw [Hot, if_neg hm] at hh
  have hl := spent hp hh.2 hr (by simp only [apex]; omega)
  simp only [front] at hs
  omega

lemma apex_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hp : Tip n (apex m i) q) : n = 2*m+1 := by
  have hf := apex_sends (p:=((apex m i).1+1, (apex m i).2)) hh (.inl rfl)
  rw [show 2*(m+1) = 2*m+1+1 by omega] at hf
  have hc : (neighbors (structureAt (2*m+1)) (apex m i)).card = 1 :=
    Finset.card_eq_one.mpr ⟨_,apex_neighbors hh⟩
  have hl := spent hp hc (nbr_iff.mpr (nbr_iff.mp hf).symm) (by simp only [apex]; omega)
  have hs := lower_time hp
  simp only [apex] at hs
  omega

lemma lifted_front_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ),t)) (liftP a u) ↔
      n = 2*t ∧ u = (2*(t:ℤ)-1,(t:ℤ)) := by
  rw [wall_front]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [front] at hs
    have ht : t < h := by omega
    have ha : a+t ≠ 0 := by
      intro he
      have h₀ := hp.1.1
      simp only [front,Ne,Prod.mk.injEq] at h₀
      omega
    have hx := front_deadline (hr t ht) ha hp
    have he := wall_neighbor hr t (by omega) ht
    rw [wall_front, ← hx, hp.2, Finset.singleton_inj] at he
    exact ⟨by omega, lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    have he := wall_neighbor hr t (by omega) (by omega)
    rw [wall_front] at he
    rw [show 2*a+2*t = 2*(a+t) by omega]
    refine ⟨?_,he⟩
    have := hr t (by omega)
    rw [Hot, if_neg (by omega : a+t ≠ 0)] at this
    exact this.1

lemma lifted_apex_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ)+1,(t:ℤ)+1)) (liftP a u) ↔
      n = 2*t+1 ∧ u = (2*(t:ℤ),(t:ℤ)) := by
  rw [wall_apex]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [apex] at hs
    have ht : t < h := by omega
    have hx := apex_deadline (hr t ht) hp
    have he := apex_neighbors (hr t ht)
    rw [← hx,hp.2,Finset.singleton_inj,←wall_front] at he
    exact ⟨by omega,lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    rw [show 2*a+(2*t+1) = 2*(a+t)+1 by omega,wall_front]
    exact ⟨hot_apex (hr t (by omega)),apex_neighbors (hr t (by omega))⟩

-- Relations on endpoint pairs make reflection and translation transparent.
def Good (S : Finset Edge) : Prop := ∀ e ∈ S, e = mkEdge e.1 e.2

def Across (p q : Point) : Point := (p.1,q.2)

def Diag (p q : Point) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

lemma edge_swap (p q : Point) : mkEdge p q = mkEdge q p := by
  by_cases h : p = q
  · rw [h]
  · unfold mkEdge
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! ht
      exact h (Prod.ext ht.1 ht.2)
    split <;> split <;> first | rfl | (simp [ptLe] at *; omega)

lemma edge_eq {p q u v : Point} (h : mkEdge p q = mkEdge u v) :
    (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  apply touches
  rw [← h]
  rcases edgeCases p q with h₀|h₀ <;> simp [h₀]

lemma good_mk (u v : Point) :
    mkEdge u v = mkEdge (mkEdge u v).1 (mkEdge u v).2 := by
  rcases edgeCases u v with h|h
  · nth_rw 2 [h]
    nth_rw 2 [h]
  · nth_rw 2 [h]
    nth_rw 2 [h]
    exact edge_swap _ _

lemma good_at (n : ℕ) : Good (structureAt n) := by
  intro e he
  obtain ⟨u,v,rfl,_⟩ := origin_of_mem _ he
  exact good_mk u v

lemma mem_iff {S : Finset Edge} (hg : Good S) {p q : Point} :
    mkEdge p q ∈ S ↔ q ∈ neighbors S p := by
  constructor
  · exact fun h => (nbr_mk h).1
  · intro h
    rcases nbr_iff.mp h with he|he
    · have hx : (p,q) = mkEdge p q := hg _ he
      rwa [← hx]
    · have hx : (q,p) = mkEdge q p := hg _ he
      rwa [edge_swap,← hx]

lemma raw_pair {S : Finset Edge} (p q : Point) :
    mkEdge p q ∈ rawCandidates S ↔ Proposes S p q ∨ Proposes S q p := by
  rw [raw_iff]
  constructor
  · rintro ⟨v,w,h,hp⟩
    rcases edge_eq h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hp
    · exact .inr hp
  · rintro (hp|hp)
    · exact ⟨p,q,rfl,hp⟩
    · exact ⟨q,p,edge_swap p q,hp⟩

lemma diagonal_pair (p q : Point) : isDiag (mkEdge p q) = true ↔ Diag p q := by
  rcases edgeCases p q with h|h <;> rw [h] <;> simp [isDiag,Diag,ne_comm]

lemma opposite_pair (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (Across p q) (Across q p) := by
  rcases edgeCases p q with h|h <;> rw [h]
  · rfl
  · exact edge_swap _ _

lemma free_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ freeCandidates S ↔ mkEdge p q ∈ rawCandidates S ∧ mkEdge p q ∉ S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ S) := by
  rw [freeCandidates, Finset.mem_filter, diagonal_pair, opposite_pair]

lemma added_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ addedEdges S ↔ mkEdge p q ∈ freeCandidates S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ freeCandidates S) := by
  rw [addedEdges, Finset.mem_filter, diagonal_pair, opposite_pair]

lemma stage_union {n : ℕ} (hn : 0 < n) :
    structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  cases n with
  | zero => omega
  | succ => rfl

lemma diag_reverse {p q : Point} (hd : Diag p q) : Diag (Across p q) (Across q p) :=
  ⟨hd.1,Ne.symm hd.2⟩

lemma no_crossing {p q : Point} (hd : Diag p q) (n : ℕ)
    (he : mkEdge p q ∈ structureAt n) :
    mkEdge (Across p q) (Across q p) ∉ structureAt n := by
  intro ho
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    simp only [structureAt,seed,Finset.mem_singleton] at he ho
    rcases edge_eq he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Across,mkEdge,ptLe] at ho
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union,added_pair] at he ho
    rcases he with he|⟨hf,hn⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ih he ho
      · exact ((free_pair _ _ _).mp hg).2.2 ⟨diag_reverse hd,he⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ((free_pair _ _ _).mp hf).2.2 ⟨hd,ho⟩
      · exact hn ⟨hd,hg⟩

lemma unit_bound {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) :
    p.1 ≤ q.1+1 ∧ q.1 ≤ p.1+1 ∧ p.2 ≤ q.2+1 ∧ q.2 ≤ p.2+1 := by
  rcases nbr_origin (nbr_mk he).1 with h|h <;>
    rcases h.2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  all_goals first | (unfold DStep at hd; omega) | (unfold AStep at ha; omega)

lemma separated {a h n : ℕ} {p q : Point} (hr : Row a h) (hn : n ≤ 2*h)
    (hp : sl p ≤ -2) (hq : 0 < sl q) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a+n) := by
  intro hm
  have hu := unit_bound hm
  simp only [liftP] at hu
  unfold sl at hp hq
  have hx : q.1 = p.1+1 := by omega
  have hy : q.2 = p.2-1 := by omega
  have hv : p.2 ≤ 2*p.1 ∨ q.2 ≤ 2*q.1 := by
    rcases nbr_origin (nbr_mk hm).1 with hv|hv
    · left
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
    · right
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
  have hs := point_bound (nbr_mk hm).1
  simp only [liftP] at hs
  let t := q.2.toNat
  have ht : (t:ℤ) = q.2 := by dsimp [t]; omega
  have hl : 2*t+1 ≤ n := by omega
  have hh := hot_edge (hr t (by omega))
  have hd : Diag (liftP a p) (liftP a q) := by simp only [liftP,Diag]; omega
  have hb := no_crossing hd _ hm
  have he : Across (liftP a p) (liftP a q) = front (a+t) t := by
    ext <;> simp only [Across,liftP,front] <;> omega
  have hf : Across (liftP a q) (liftP a p) = apex (a+t) t := by
    ext <;> simp only [Across,liftP,apex] <;> omega
  rw [he,hf] at hb
  exact hb (stage_mono (by omega : 2*(a+t)+1 ≤ 2*a+n) hh)

lemma lift_zero (p : Point) : liftP 0 p = p := by simp [liftP]

lemma is_wall {p : Point} (hp : -1 ≤ sl p) (hq : sl p ≤ 0) (hy : p.2 ≤ 2*p.1) :
    (∃ t : ℕ, p = (2*(t:ℤ),(t:ℤ))) ∨ (∃ t : ℕ, p = (2*(t:ℤ)+1,(t:ℤ)+1)) := by
  unfold sl at hp hq
  by_cases he : p.1=2*p.2
  · exact .inl ⟨p.2.toNat,by ext <;> dsimp <;> omega⟩
  · exact .inr ⟨(p.2-1).toNat,by ext <;> dsimp <;> omega⟩

lemma wall_tip {a h n : ℕ} {p u : Point} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hp : -1 ≤ sl p) (hq : sl p ≤ 0) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hy : p.2 ≤ 2*p.1
  · rcases is_wall hp hq hy with ⟨t,rfl⟩|⟨t,rfl⟩
    · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_front_tip hr hn hn').trans he.symm
    · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_apex_tip hr hn').trans he.symm
  · constructor
    · intro ht
      have := ht.1.2.2
      simp only [liftP] at this
      omega
    · exact fun ht => (hy ht.1.2.2).elim

lemma turn_shift (a : ℕ) (u v w : Point) :
    Turn (liftP a u) (liftP a v) (liftP a w) ↔ Turn u v w := by
  simp only [Turn,liftP,add_sub_add_right_eq_sub]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  rw [Prod.ext_iff,Prod.ext_iff]
  dsimp
  omega

def Extra (p q : Point) : Prop :=
  (p = (0,0) ∧ q = (-1,1)) ∨ (q = (0,0) ∧ p = (-1,1))

def Same (a n : ℕ) : Prop :=
  ∀ p q : Point, sl p ≤ 0 → sl q ≤ 0 → ¬Extra p q →
    (mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n) ↔ mkEdge p q ∈ structureAt n)

lemma star_iff {a h n : ℕ} (hr : Row a h) (hn : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ -2) (hy : p.2 ≤ 2*p.1) (q : Point) :
    liftP a q ∈ neighbors (structureAt (2*a+n)) (liftP a p) ↔ q ∈ neighbors (structureAt n) p := by
  rw [← mem_iff (good_at _),← mem_iff (good_at _)]
  by_cases hq : sl q ≤ 0
  · apply hm p q (by omega) hq
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · norm_num [sl] at hp
    · norm_num at hy
  · have hl := separated hr hn.le hp (lt_of_not_ge hq)
    have hs := separated (local_row h) hn.le hp (lt_of_not_ge hq)
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact iff_of_false hl hs

lemma tip_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (u : Point) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hw : -1 ≤ sl p
  · exact wall_tip hr hn hn' hw hp
  have hl : Active (liftP a p) ↔ Active p := by
    unfold sl at hp hw
    simp only [Active,Ne,liftP,Prod.ext_iff]
    omega
  unfold Tip
  rw [hl]
  apply and_congr_right
  intro ha
  have hx := star_iff hr hn' hm (show sl p ≤ -2 by omega) ha.2.2
  constructor
  · intro he
    ext v
    rw [←hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]
  · intro he
    ext v
    obtain ⟨w,rfl⟩ := lift_surj a v
    rw [hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]

lemma propose_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (q : Point) :
    Proposes (structureAt (2*a+n)) (liftP a p) (liftP a q) ↔ Proposes (structureAt n) p q := by
  constructor
  · rintro ⟨ha,v,hv,hd⟩
    obtain ⟨u,rfl⟩ := lift_surj a v
    have hh := (tip_iff hr hn hn' hm hp u).mp ⟨ha,hv⟩
    exact ⟨hh.1,u,hh.2,(turn_shift _ _ _ _).mp hd⟩
  · rintro ⟨ha,u,hu,hd⟩
    have hh := (tip_iff hr hn hn' hm hp u).mpr ⟨ha,hu⟩
    exact ⟨hh.1,liftP a u,hh.2,(turn_shift _ _ _ _).mpr hd⟩

lemma raw_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∈ rawCandidates (structureAt (2*a+n)) ↔
      mkEdge p q ∈ rawCandidates (structureAt n) := by
  rw [raw_pair,raw_pair,propose_iff hr hn hn' hm hp,propose_iff hr hn hn' hm hq]

lemma across_shift (a : ℕ) (p q : Point) :
    Across (liftP a p) (liftP a q) = liftP a (Across p q) := rfl

lemma shift_diag (a : ℕ) (p q : Point) : Diag (liftP a p) (liftP a q) ↔ Diag p q := by
  simp [Diag,liftP]

lemma not_extra {p : Point} (ha : Active p) (q : Point) :
    ¬Extra p q ∧ ¬Extra (Across p q) (Across q p) := by
  simp only [Extra,Across,Prod.ext_iff,Active,Ne] at *
  omega

lemma inside_cross {p q : Point} (hp : sl p ≤ -2) {n : ℕ}
    (h : Proposes (structureAt n) p q) :
    sl (Across p q) ≤ 0 ∧ sl (Across q p) ≤ 0 := by
  simp only [sl,Across] at hp ⊢
  rcases (propose_time h).2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  · unfold DStep at hd
    omega
  · unfold AStep at ha
    omega

lemma across_twice (p q : Point) : Across (Across p q) (Across q p) = p := rfl

lemma inside_add {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ -2) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ addedEdges (structureAt (2*a+n)) ↔
      mkEdge p q ∈ addedEdges (structureAt n) := by
  obtain ⟨hx,hy⟩ := inside_cross hp ha
  obtain ⟨he,hc⟩ := not_extra ha.1 q
  have hl : sl p ≤ 0 := by omega
  simp only [added_pair, free_pair, across_shift, shift_diag, across_twice,
    raw_match hr hn hn' hm hl hq, raw_match hr hn hn' hm hx hy, hm p q hl hq he,
    hm (Across p q) (Across q p) hx hy hc]

lemma emit_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) ∈
      structureAt (2*a+2*t+1) := by
  obtain ⟨hl,hx⟩ := wall_west hr t ht hm
  let x : ℤ := 2*(t:ℤ)+a
  let y : ℤ := (t:ℤ)-1+2*(a:ℤ)
  have hb := fire_west (x:=x) (y:=y) hl hx
    (by simp only [front,Prod.mk.injEq,x,y]; omega)
  have he : mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) =
      ((x,y+1),(x+1,y)) := by
    unfold mkEdge
    rw [if_pos]
    · simp only [liftP,x,y,Prod.mk.injEq,true_and,and_true]
      omega
    · simp [ptLe,liftP]
  rw [he,show 2*a+2*t+1 = 2*(a+t-1+1)+1 by omega]
  exact (Finset.mem_sdiff.mp hb).1

lemma wall_fire {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    {p q : Point} (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hc : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n+1) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip n p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · rw [wall_front,wall_apex,show 2*a+2*t+1 = 2*(a+t)+1 by omega]
      exact hot_edge (hr t hm)
    · simpa [sub_eq_add_neg] using emit_west hr t (by omega) hm
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    rw [wall_apex,show 2*a+(2*t+1)+1 = 2*(a+t+1) by omega,
      edge_swap,mem_iff (good_at _)]
    apply apex_sends (hr t hm)
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · left
      ext <;> simp only [liftP,apex] <;> omega
    · right
      ext <;> simp only [liftP,apex] <;> omega

lemma left_low {a n : ℕ} {p q : Point} (hp : sl p ≤ 0) (hn : n ≤ 2*a+1)
    (ho : Origin n (liftP a p) (liftP a q)) :
    p = (0,0) ∧ n = 2*a+1 := by
  obtain ⟨ha,_,_,hu,_⟩ := ho
  simp only [sl,liftP,Active,Prod.ext_iff] at hp ha hu ⊢
  omega

lemma empty_start (a : ℕ) (p q : Point) (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a) := by
  intro he
  rcases nbr_origin (nbr_mk he).1 with h|h
  · have := (left_low hp (by omega) h).2
    omega
  · have := (left_low hq (by omega) h).2
    omega

lemma first_source {a : ℕ} {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) (hex : ¬ Extra p q)
    (ho : Origin (2*a+1) (liftP a p) (liftP a q)) : p = (0,0) ∧ q = (1,1) := by
  obtain ⟨rfl,_⟩ := left_low hp le_rfl ho
  have hh : q ≠ (-1,1) := fun h => hex (.inl ⟨rfl,h⟩)
  refine ⟨rfl,?_⟩
  rcases ho.2.2.2.2 with ⟨hd,_⟩|⟨ha,t,ht,hx,hy,hz⟩
  · simp only [DStep,liftP,sl,Ne,Prod.ext_iff] at hh hd hq ⊢
    omega
  · simp only [AStep,liftP,sl] at ha hx hy hz hq
    ext <;> dsimp <;> omega

lemma extra_symm {p q : Point} (h : ¬Extra p q) : ¬Extra q p := fun he => h he.symm

lemma same_one (a : ℕ) : Same a 1 := by
  intro p q hp hq hx
  constructor
  · intro he
    rcases nbr_origin (nbr_mk he).1 with h|h
    · obtain ⟨rfl,rfl⟩ := first_source hp hq hx h
      exact Finset.mem_singleton_self _
    · obtain ⟨rfl,rfl⟩ := first_source hq hp (extra_symm hx) h
      rw [edge_swap]
      exact Finset.mem_singleton_self _
  · intro he
    have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    have hf : liftP a (0,0) = front a 0 := by ext <;> simp [liftP,front]
    have hg : liftP a (1,1) = apex a 0 := by ext <;> simp [liftP,apex] <;> omega
    rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [hf,hg]
      exact hot_edge (hot_left a)
    · rw [hf,hg,edge_swap]
      exact hot_edge (hot_left a)

lemma one_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+(n+1)) ↔
      mkEdge p q ∈ structureAt (n+1) := by
  by_cases hw : -1 ≤ sl p
  · have hg := wall_fire hr hn hn' hw hp ha
    have hl := wall_fire (local_row h) hn hn' hw hp ha
    simp only [mul_zero,zero_add,lift_zero] at hl
    exact iff_of_true hg hl
  · rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq (not_extra ha.1 q).1,
      inside_add hr hn hn' hm (show sl p ≤ -2 by omega) hq ha]

lemma same_next {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) : Same a (n+1) := by
  intro p q hp hq hne
  by_cases hc : mkEdge p q ∈ rawCandidates (structureAt n)
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact one_match hr hn hn' hm hp hq ha
    · rw [edge_swap (liftP a p),edge_swap p]
      exact one_match hr hn hn' hm hq hp ha
  · have hg : mkEdge (liftP a p) (liftP a q) ∉ addedEdges (structureAt (2*a+n)) :=
      fun he => hc ((raw_match hr hn hn' hm hp hq).mp (raw_of_added he))
    have hl : mkEdge p q ∉ addedEdges (structureAt n) := fun he => hc (raw_of_added he)
    rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq hne]
    tauto

lemma same_all {a h : ℕ} (hr : Row a h) (n : ℕ) (hn : n ≤ 2*h) : Same a n := by
  induction n with
  | zero =>
    intro p q hp hq _
    rw [Nat.add_zero]
    exact iff_of_false (empty_start a p q hp hq) (by simp [structureAt])
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n; exact same_one a
    exact same_next hr (by omega) (by omega) (ih (by omega))

lemma from_raw {n : ℕ} {e : Edge} (he : e ∈ structureAt n) :
    e = mkEdge (0,0) (1,1) ∨ ∃ m : ℕ, 0 < m ∧ m < n ∧ e ∈ rawCandidates (structureAt m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one => exact .inl (Finset.mem_singleton.mp he)
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union] at he
    rcases he with he|he
    · rcases ih he with hs|⟨m,hm,hn,hg⟩
      · exact .inl hs
      · exact .inr ⟨m,hm,by omega,hg⟩
    · exact .inr ⟨_,Nat.succ_pos _,Nat.lt_succ_self _,raw_of_added he⟩

lemma no_extra {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) : ¬Extra p q := by
  rcases from_raw he with hs|⟨m,_,_,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Extra]
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact (not_extra ha.1 q).1
    · exact extra_symm (not_extra ha.1 p).1

lemma exterior_offer {h : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt (2*h))
    (hq : 0 < sl q) :
    ∃ m : ℕ, 0 < m ∧ m < 2*h ∧ -1 ≤ sl p ∧ sl p ≤ 0 ∧ Proposes (structureAt m) p q := by
  rcases from_raw he with hs|⟨m,hm,hn,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sl] at hq
  rcases (raw_pair _ _).mp hc with ha|ha
  · refine ⟨m,hm,hn,?_,sub_nonpos.mpr ha.1.2.1,ha⟩
    by_contra! hg
    have hs := separated (local_row h) (le_refl (2*h)) (show sl p ≤ -2 by omega) hq
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact hs he
  · have := ha.1.2.1
    unfold sl at hq
    omega

lemma exterior_time {h m : ℕ} {p q : Point} (hn : 0 < m) (hn' : m < 2*h)
    (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hq : 0 < sl q) (hc : Proposes (structureAt m) p q) :
    3*(m:ℤ) ≤ 2*(p.1+p.2) ∧ 3*(m:ℤ) ≤ 2*(q.1+q.2) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip m p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega

lemma outside_match {h a j : ℕ} {p q : Point} (hr : Row a h) (hq : 0 < sl q)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  obtain ⟨m,hn,hn',hp,hd,hc⟩ := exterior_offer he hq
  have ⟨hx,hy⟩ := exterior_time hn hn' hp hd hq hc
  constructor
  · intro hg
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hg).1 with h₁|h₁ <;>
        have hs := h₁.2.2.2.1 <;> simp only [liftP] at hs <;> omega
    have hf := wall_fire (local_row h) hn hn' hp hd hc
    simp only [lift_zero,mul_zero,zero_add] at hf
    exact stage_mono ht hf
  · intro hl
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hl).1 with h₁|h₁ <;> have hs := h₁.2.2.2.1 <;> omega
    exact stage_mono (show 2*a+m+1 ≤ 2*a+j by omega) (wall_fire hr hn hn' hp hd hc)

lemma first_copy {h a j : ℕ} {p q : Point} (hr : Row a h) (hj : j ≤ 2*h)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  by_cases hq : sl q ≤ 0
  · by_cases hp : sl p ≤ 0
    · exact same_all hr j hj p q hp hq (no_extra he)
    · rw [edge_swap (liftP a p),edge_swap p]
      exact outside_match hr (lt_of_not_ge hp) (by rwa [edge_swap])
  · exact outside_match hr (lt_of_not_ge hq) he

def Mirror (S : Finset Edge) : Prop :=
  ∀ p q : Point, mkEdge p q ∈ S ↔ mkEdge p.swap q.swap ∈ S

lemma tip_ne {n : ℕ} {v u : Point} (ht : Tip n v u) : u ≠ v := by
  rcases tip_time ht.1.1 _ ht.2 with ⟨hd,_⟩|⟨ha,_⟩
  · rintro rfl
    unfold DStep at hd
    omega
  · rintro rfl
    unfold AStep at ha
    omega

lemma swap_turn {u v w : Point} (hne : u ≠ v) (h : Turn u v w) :
    Turn u.swap v.swap w.swap := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d.swap,?_,rfl⟩
  by_cases hx : v.1-u.1 = 0
  · have hy : v.2-u.2 ≠ 0 := by
      intro hy
      exact hne (Prod.ext (by omega) (by omega))
    simp [branchDirs,hx,hy] at hd ⊢
    rcases hd with rfl|rfl <;> simp
  · by_cases hy : v.2-u.2 = 0
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp

lemma mirror_tip {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point} (ht : Tip n p q) :
    Tip n p.swap q.swap := by
  constructor
  · have ⟨h,hx,hy⟩ := ht.1
    exact ⟨fun he => h (congrArg Prod.swap he),hy,hx⟩
  · ext w
    have hh := hm p w.swap
    rw [Prod.swap_swap,mem_iff (good_at _),mem_iff (good_at _),ht.2,Finset.mem_singleton] at hh
    rw [←hh,Finset.mem_singleton]
    exact ⟨fun h => congrArg Prod.swap h,fun h => congrArg Prod.swap h⟩

lemma mirror_offer {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point}
    (hp : Proposes (structureAt n) p q) : Proposes (structureAt n) p.swap q.swap := by
  obtain ⟨ha,u,hu,hd⟩ := hp
  have hf := mirror_tip hm (p:=p) (q:=u) ⟨ha,hu⟩
  exact ⟨hf.1,u.swap,hf.2,swap_turn (tip_ne (n:=n) ⟨ha,hu⟩) hd⟩

lemma mirror_raw {n : ℕ} (hm : Mirror (structureAt n)) : Mirror (rawCandidates (structureAt n)) := by
  intro p q
  rw [raw_pair,raw_pair]
  constructor <;> exact Or.imp (mirror_offer hm) (mirror_offer hm)

lemma mirror_across {S : Finset Edge} (hm : Mirror S) (p q : Point) :
    mkEdge (Across p q) (Across q p) ∈ S ↔
      mkEdge (Across p.swap q.swap) (Across q.swap p.swap) ∈ S := by
  rw [hm (Across p q) (Across q p),edge_swap]
  rfl

lemma diag_swap (p q : Point) : Diag p.swap q.swap ↔ Diag p q := and_comm

lemma mirror_free {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (freeCandidates (structureAt n)) := by
  intro p q
  rw [free_pair,free_pair,mirror_raw hm p q,hm p q,diag_swap,mirror_across hm]

lemma mirror_added {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (addedEdges (structureAt n)) := by
  intro p q
  rw [added_pair,added_pair,mirror_free hm p q,diag_swap,mirror_across (mirror_free hm)]

lemma mirror_at (n : ℕ) : Mirror (structureAt n) := by
  induction n using Nat.twoStepInduction with
  | zero => intro p q; simp [structureAt]
  | one =>
    have aux : ∀ p q : Point, mkEdge p q ∈ structureAt 1 → mkEdge p.swap q.swap ∈ structureAt 1 := by
      intro p q hp
      have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp hp
      rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Finset.mem_singleton_self _
      · rw [edge_swap]; exact Finset.mem_singleton_self _
    exact fun p q => ⟨aux p q,aux p.swap q.swap⟩
  | more n _ ih =>
    intro p q
    rw [stage_union (Nat.succ_pos _),Finset.mem_union, Finset.mem_union, ih p q,
      mirror_added ih p q]


end NarrowLast

end

section

/- Stock adapter for the side handoff and the roof. NarrowSideInput is the
   independently merged A194443.R1.H3.R1.H2 geometric prefix (the later theorem is unnecessary).
   Compile privately; the official submission import rules are stricter. -/
namespace Wider70SideStock
open NarrowLastSeven
open NarrowLast

abbrev S443 := OMA.S_oeis_a194443.structureAt
abbrev M443 := OMA.S_oeis_a194443.mkEdge
abbrev N443 := OMA.S_oeis_a194443.neighbors
abbrev S697 := DyadicTopTwo.narrowGraph
abbrev M697 := OMA.S_oeis_a194697.mkEdge
abbrev N697 := OMA.S_oeis_a194697.neighbors

theorem same_edge (p q : P) : M443 p q = M697 p q := by
  unfold M443 M697 OMA.S_oeis_a194443.mkEdge OMA.S_oeis_a194697.mkEdge
    OMA.S_oeis_a194443.ptLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem same_opp (e : P×P) :
    OMA.S_oeis_a194443.oppDiag e = OMA.S_oeis_a194697.oppDiag e :=
  same_edge _ _

private theorem same_raw (S : Finset (P×P)) :
    OMA.S_oeis_a194443.rawCandidates S =
      OMA.S_oeis_a194697.rawCandidates OMA.S_oeis_a194697.narrowActive S := by
  simp only [OMA.S_oeis_a194443.rawCandidates,OMA.S_oeis_a194443.vertices,
    OMA.S_oeis_a194697.rawCandidates, OMA.S_oeis_a194697.narrowActive,decide_eq_true_eq,
    same_edge, show OMA.S_oeis_a194443.neighbors = OMA.S_oeis_a194697.neighbors from rfl,
    show OMA.S_oeis_a194443.branchDirs = OMA.S_oeis_a194697.branchDirs from rfl]

private theorem same_step (S : Finset (P×P)) :
    OMA.S_oeis_a194443.step S =
      OMA.S_oeis_a194697.step OMA.S_oeis_a194697.narrowActive S := by
  simp only [OMA.S_oeis_a194443.step,OMA.S_oeis_a194443.addedEdges,
    OMA.S_oeis_a194443.freeCandidates,OMA.S_oeis_a194697.step,
    OMA.S_oeis_a194697.addedEdges,same_raw,same_opp,
    show OMA.S_oeis_a194443.isDiag = OMA.S_oeis_a194697.isDiag from rfl]

theorem catalogue_snapshots (n : Nat) : S443 (n+1) = S697 n := by
  induction n with
  | zero =>
    simp only [S443,S697,OMA.S_oeis_a194443.structureAt,DyadicTopTwo.narrowGraph,
      Function.iterate_zero_apply,OMA.S_oeis_a194443.seed,OMA.S_oeis_a194697.narrowSeed,
      same_edge]
  | succ n ih =>
    change S443 (n+1+1) = DyadicTopTwo.narrowGraph (n+1)
    rw [DyadicTopTwo.narrow_succ]
    change OMA.S_oeis_a194443.step (S443 (n+1)) = _
    rw [ih,same_step]

theorem actual_neighbor {n : Nat} (n0 : 0 < n) (p q : P) :
    Wider70Stock.actual n p q ↔ q ∈ N443 (S443 n) p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  change q∈N697 (S697 k) p ↔ q∈N697 (S443 (k+1)) p
  rw [catalogue_snapshots]

theorem actual_edge {n : Nat} (n0 : 0 < n) (p q : P) :
    Wider70Stock.actual n p q ↔ M443 p q ∈ S443 n :=
  (actual_neighbor n0 p q).trans (NarrowLast.mem_iff (NarrowLast.good_at n)).symm

theorem actual_monotone {m n : Nat} (m0 : 0 < m) (b : m ≤ n) {p q : P}
    (e : Wider70Stock.actual m p q) : Wider70Stock.actual n p q :=
  (actual_edge (by omega) p q).mpr
    (NarrowLast.stage_mono b ((actual_edge m0 p q).mp e))

private theorem same_lift (h : Nat) (p : P) :
    liftSide (h:Int) p = NarrowLast.liftP h p := by
  apply Prod.ext
  · change (h:Int)+p.1=p.1+h
    omega
  · change 2*(h:Int)+p.2=p.2+2*(h:Int)
    omega

private theorem actual_turn {u p q : P} (f : turn u p q) : NarrowLast.Turn u p q := by
  have dir := (Wider70Stock.same_turn u p q).mp f
  refine ⟨(q.1-p.1,q.2-p.2),dir,?_⟩
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

abbrev Shot (n : Nat) (p q : P) : Prop :=
  NarrowLast.Proposes (S443 n) p q ∧ M443 p q ∈ OMA.S_oeis_a194443.freeCandidates (S443 n)

theorem actual_shot {n : Nat} (n0 : 0 < n) {u p q : P}
    (f : free Wider70Stock.actual n u p q) : Shot n p q := by
  have H : NarrowLast.Proposes (S443 n) p q := by
    refine ⟨f.1,u,?_,actual_turn f.2.2.1⟩
    ext w
    rw [Finset.mem_singleton,←actual_neighbor n0 p w]
    exact f.2.1 w
  refine ⟨H,(NarrowLast.free_pair _ _ _).mpr ⟨(NarrowLast.raw_pair _ _).mpr (.inl H),?_,?_⟩⟩
  · exact fun x => f.2.2.2.1 ((actual_edge n0 _ _).mpr x)
  · rintro ⟨⟨dx,dy⟩,x⟩
    exact f.2.2.2.2 ⟨dx,dy,(actual_edge n0 _ _).mpr x⟩

theorem actual_reflection : reflectInvariant Wider70Stock.actual := by
  intro t p q e
  cases t with
  | zero => exact False.elim e
  | succ m =>
    have h : 0 < m+1 := Nat.succ_pos _
    change Wider70Stock.actual (m+1) p.swap q.swap
    exact (actual_edge h _ _).mpr
      ((NarrowLast.mirror_at _ p q).mp ((actual_edge h _ _).mp e))

theorem actual_seed : seedTipModel Wider70Stock.actual := by
  intro u p q f
  have e := (actual_edge (show (0:Nat) < 1 by decide) p u).mp ((f.2.1 u).mpr rfl)
  change M443 p u ∈ OMA.S_oeis_a194443.seed at e
  rcases NarrowLast.edge_eq (Finset.mem_singleton.mp e) with h|h
  · exact False.elim (f.1.1 h.1)
  · exact ⟨h.2,h.1⟩

def railPoint (h i : Nat) : P := shiftPoint h (roofPoint h i)

theorem railEdgePresent {h i : Nat} (H : ∃ k : Nat, h=2^k) (hn : 0 < i) (hi : i ≤ 2*h) :
    Wider70Stock.actual (2*h+i) (railPoint h (i-1)) (railPoint h i) := by
  obtain ⟨k,rfl⟩ := H
  have e := touched_at_roof_birth Wider70Stock.actual_flow k (i-1) (by omega)
  change Wider70Stock.actual (2*2^k+(i-1+1))
    (railPoint (2^k) (i-1)) (railPoint (2^k) (i-1+1)) at e
  rwa [show i-1+1=i by omega] at e

theorem stock_side_snapshot {h : Nat} (H : ∃ k : Nat, h=2^k) :
    SideSnapshot Wider70Stock.actual h := by
  have pos : 0 < h := by obtain ⟨k,rfl⟩ := H; positivity
  have row : NarrowLast.Row h h := by
    obtain ⟨k,rfl⟩ := H
    exact NarrowLast.dyadic_row k
  constructor
  · intro p q e
    have a := (actual_edge (show 0 < 2*h by omega) _ _).mp e
    have b := (NarrowLast.first_copy row (j:=2*h) (Nat.le_refl _) a).mpr a
    rw [show 2*h+2*h=4*h by omega] at b
    rw [same_lift,same_lift]
    exact (actual_edge (by omega) _ _).mpr b
  · intro u p q e pin qin
    have j0 : 0 < 2*h-1 := by omega
    have j1 : 2*h-1 < 2*h := by omega
    have n_eq : 2*h+(2*h-1)=4*h-1 := by omega
    have hp : NarrowLast.sl p ≤ 0 := by simp only [NarrowLast.sl,liftSide,inLeftSide] at pin ⊢; omega
    have hq : NarrowLast.sl q ≤ 0 := by simp only [NarrowLast.sl,liftSide,inLeftSide] at qin ⊢; omega
    have g := actual_shot (show 0 < 4*h-1 by omega) e
    rw [same_lift,same_lift,←n_eq] at g
    have same := NarrowLast.same_all row (2*h-1) (by omega)
    have gp := (NarrowLast.propose_iff row j0 j1 same hp q).mp g.1
    have born : M443 p q ∈ S443 (2*h) := by
      by_cases deep : NarrowLast.sl p≤ -2
      · have newer : Wider70Stock.actual (2*h+(2*h-1)+1)
            (liftSide (h:Int) p) (liftSide (h:Int) q) := by
          apply (Wider70Stock.actual_flow.nextNear _ _ _ (by omega)).mpr
          exact .inr (.inl ⟨u,by simpa only [n_eq] using e⟩)
        have seen := (actual_edge (by omega) _ _).mp newer
        rw [same_lift,same_lift] at seen
        change M443 (NarrowLast.liftP h p) (NarrowLast.liftP h q) ∈
          OMA.S_oeis_a194443.structureAt (2*h+(2*h-1)+1) at seen
        rw [NarrowLast.stage_union (by omega)] at seen
        have no := ((NarrowLast.free_pair _ _ _).mp g.2).2.1
        have add := (Finset.mem_union.mp seen).resolve_left no
        have a := (NarrowLast.inside_add row j0 j1 same deep hq gp).mp add
        rw [show 2*h=2*h-1+1 by omega]
        exact NarrowLast.newly j0.ne' a
      · have x := NarrowLast.wall_fire (NarrowLast.local_row h) j0 j1 (show -1 ≤ NarrowLast.sl p by omega) hp gp
        simpa [NarrowLast.liftP,show 2*h-1+1=2*h by omega] using x
    apply (actual_edge (by omega) _ _).mpr
    rwa [show M443 q p=M443 p q from NarrowLast.edge_swap q p]
  · intro i lt
    by_cases i0 : i=0
    · subst i
      obtain ⟨k,rfl⟩ := H
      have e := left_base_neighbor Wider70Stock.actual_flow k
      change Wider70Stock.actual (2*2^k)
        (railPoint (2^k) 0) (south (railPoint (2^k) 0)) at e
      have pt : railPoint (2^k) 0=liftSide ((2^k:Nat):Int) (0,0) := by
        simp [railPoint,shiftPoint,roofPoint,liftSide,Prod.mk.injEq]
        omega
      rw [pt] at e
      exact ⟨_,actual_monotone (by omega) (by omega) e⟩
    · have e := railEdgePresent H (i:=2*i) (by omega) (by omega)
      have exactPt : railPoint h (2*i)=liftSide (h:Int) (2*(i:Int),i) := by
        simp [railPoint,shiftPoint,roofPoint,liftSide,Prod.mk.injEq]
        omega
      rw [exactPt] at e
      exact ⟨_,actual_monotone (by omega) (by omega) (Wider70Stock.actual_flow.edgeSym _ _ _ e)⟩
  · intro i i0 l
    have e := railEdgePresent H (i:=2*i-1) (by omega) (by omega)
    have exactPt : railPoint h (2*i-1)=liftSide (h:Int) (2*(i:Int)-1,i) := by
      simp [railPoint,shiftPoint,roofPoint,liftSide,Prod.mk.injEq]
      omega
    rw [exactPt] at e
    exact ⟨_,actual_monotone (by omega) (by omega) (Wider70Stock.actual_flow.edgeSym _ _ _ e)⟩

end Wider70SideStock

end

section

namespace NarrowLastSeven

/-- The exterior alternative needs the side comparison, not room quiet. -/
theorem terminal_outside_independent {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    {h : Nat} (H : 0 < h) (B : onlyExtreme N h) (R : occupiedRear N h)
    (side : SideSnapshot N h) {u p q : P} (f : free N (4*h) u p q)
    (out : ¬relativeRoom h p) :
    p=(2*(h:Int),4*(h:Int)) ∨ p=(4*(h:Int),2*(h:Int)) := by
  have before : free N ((4*h-1)+1) u p q := by rwa [show 4*h-1+1=4*h by omega]
  have off := no_even_axis_single F S (by omega) (by omega) before
  by_cases l : inLeftSide (h:Int) p
  · exact .inl (side_terminal_handoff F H side (onlyExtreme_implies_trapped B) f off l)
  · by_cases r : inLeftSide (h:Int) (mirrorPoint p)
    · have m := reflect_valid_free F.flow S (free_parent_ne F (by omega) f) f
      have x := side_terminal_handoff F H side (onlyExtreme_implies_trapped B) m off.symm r
      exact .inr ((mirror_involution p).symm.trans (congrArg mirrorPoint x))
    · have rel : free N (2*h+(2*h-1+1)) u p q := by
        rwa [show 2*h+(2*h-1+1)=4*h by omega]
      have above := all_free_beyond_rear F h (2*h-1) (by omega) B R rel
      exact False.elim (out ⟨above,by unfold inLeftSide at l; omega,by
        unfold inLeftSide mirrorPoint at r
        dsimp only at r
        omega⟩)


end NarrowLastSeven

end

section

namespace Wider70RegisteredLeaves
open OMA.S_oeis_a194697
open NarrowLastSeven
open Wider70Stock
open Wider70SideStock

private def catalogAt (n : Nat) : Finset Edge := (step narrowActive)^[n-1] narrowSeed
private def legal (N : Finset Edge) (p q : Point) : Prop :=
  narrowActive p=true ∧ ∃u,neighbors N p={u} ∧
    (q.1-p.1,q.2-p.2)∈branchDirs (p.1-u.1,p.2-u.2) ∧
    mkEdge p q∉N ∧ ¬(isDiag (mkEdge p q)=true ∧ oppDiag (mkEdge p q)∈N)

private theorem catalog_legal {n : Nat} (pos : 0 < n) (p q : Point) :
    legal (catalogAt n) p q ↔ ∃ u, free actual n u p q := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have A : catalogAt (t+1)=DyadicTopTwo.narrowGraph t := by simp [catalogAt,DyadicTopTwo.narrowGraph]
  rw [A]
  constructor
  · rintro ⟨e,u,a,b,c,d⟩
    exact ⟨u,(same_free t u p q).mpr ⟨e,a,b,c,d⟩⟩
  · rintro ⟨u,H⟩
    obtain ⟨e,a,b,c,d⟩ := (same_free t u p q).mp H
    exact ⟨e,u,a,b,c,d⟩

private theorem only_actual {h : Nat} (pos : 0 < h)
    (B : ∀ p q, legal (catalogAt (2*h)) p q → p=((h:Int),2*(h:Int)) ∨ p=(2*(h:Int),(h:Int))) :
    onlyExtreme actual h := by
  intro u p q f
  exact B p q ((catalog_legal (by omega) p q).mpr ⟨u,f⟩)

theorem registered_H3 : OMA.R_oeis_a194697_R1_H1_R1.H3 := by
  dsimp only [OMA.R_oeis_a194697_R1_H1_R1.H3]
  intro k prior p q f ex
  let h : Nat := 2^k
  have pos : 0 < h := Nat.pow_pos (by decide)
  have B := only_actual pos prior
  obtain ⟨u,g⟩ := (catalog_legal (show 0 < 4*h by omega) p q).mp f
  exact terminal_outside_independent actual_phase actual_reflection pos B
    (original_dyadic_rear actual_flow k) (stock_side_snapshot ⟨k,rfl⟩) g ex


end Wider70RegisteredLeaves

end

theorem OMA.solution : OMA.R_oeis_a194697_R1_H1_R1.H3 :=
  Wider70RegisteredLeaves.registered_H3
