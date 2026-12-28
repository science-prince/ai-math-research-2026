import Lean

set_option maxHeartbeats 1300000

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
  3*(h:Int)<height p ∧ 2*p.2-p.1<3*(h:Int) ∧ 2*p.1-p.2<3*(h:Int)

theorem relativeRoom_active {h : Nat} {p : P} (R : relativeRoom h p) : active p := by
  have z : 0≤(h:Int) := Int.natCast_nonneg h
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

theorem freshIncoming (F : Flow N) {t : Nat} {p u : P} (T : 1≤t)
    (s : single N (t+1) p u) (fr : ¬touched N t p) :
    ∃ v, free N t v u p := by
  rcases (F.nextNear _ _ _ T).mp ((s u).mpr rfl) with old|⟨v,f⟩|b
  · exact False.elim (fr ⟨u,old⟩)
  · exact False.elim (fr ⟨v,touches f⟩)
  · exact b

theorem phaseUnit (F : PhaseRows N) {t : Nat} {u p q : P} (T : 1≤t)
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

theorem free_reaches_cone (F : PhaseRows N) (h n : Nat) (H : 1≤h) (B : extremalBase N h)
    {u p q : P} (freeMove : free N (2*h+n) u p q) :
    p.1≤(h:Int)+n ∨ p.2≤(h:Int)+n := by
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

theorem fresh_head_reaches_cone (F : PhaseRows N) (h n : Nat) (H : 1≤h)
    (B : extremalBase N h) {p u : P} (edge : single N (2*h+(n+1)) p u)
    (fresh : ¬touched N (2*h+n) p) :
    p.1≤(h:Int)+(n+1) ∨ p.2≤(h:Int)+(n+1) := by
  have e : single N (2*h+n+1) p u := by simpa [Nat.add_assoc] using edge
  obtain ⟨w,prev⟩ := freshIncoming F.flow (by omega) e fresh
  have a := free_reaches_cone F h n H B prev
  have m := phaseUnit F (by omega) prev
  unfold diagMove axisMove at m
  omega

theorem fresh_head_offer_guards (F : PhaseRows N) {h n : Nat} (H : 1≤h)
    (B : extremalBase N h) (S : reflectInvariant N)
    {p u q : P} (edge : single N (2*h+(n+1)) p u) (fresh : ¬touched N (2*h+n) p)
    (T : turn u p q) :
      (p.1≤(h:Int)+(n+1) ∨ p.2≤(h:Int)+(n+1)) ∧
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

theorem active_first_beyond_rear {h : Nat} {u p q : P} (F : Flow N) (H : 1≤h)
    (B : onlyExtreme N h) (f : free N (2*h) u p q) (a : active q) :
    3*(h:Int)<height q := by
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

theorem touched_stays (F : Flow N) (t n : Nat) {p : P} (T : 1≤t)
    (start : touched N t p) : touched N (t+n) p := by
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨r,e⟩ := ih
    exact ⟨r,(F.nextNear (t+n) p r (by omega)).mpr (.inl e)⟩

theorem all_free_beyond_rear (F : PhaseRows N) (h n : Nat)
    (H : 1≤h) (B : onlyExtreme N h) (R : occupiedRear N h)
    {u p q : P} (f : free N (2*h+(n+1)) u p q) : 3*(h:Int)<height p := by
  have ff : free N (2*h+n+1) u p q := by simpa [Nat.add_assoc] using f
  obtain ⟨v,prev⟩ := F.flow.incoming (2*h+n) _ _ _ (by omega) ff
  cases n with
  | zero => exact active_first_beyond_rear F.flow H B prev ff.1
  | succ n =>
    have old := all_free_beyond_rear F h n H B R prev
    have M := phaseUnit F (by omega) prev
    have low : 3*(h:Int)-1≤height p := by
      unfold diagMove axisMove at M
      unfold height at old ⊢
      omega
    by_cases hit : 3*(h:Int)<height p
    · exact hit
    · have I := R _ ff.1 low (Int.le_of_not_gt hit)
      have T := touched_stays F.flow (2*h) (n+1) (by omega) I
      exact False.elim (F.flow.newborn _ _ _ _ (by omega) ff T)
termination_by n

theorem no_even_axis_single (F : PhaseRows N) (S : reflectInvariant N)
    {t : Nat} {u p q : P} (T : 1≤t) (odd : t%2=1)
    (f : free N (t+1) u p q) : p.1≠p.2 := by
  intro onAxis
  have parent := axis_single_parent S onAxis f.2.1
  obtain ⟨v,prev⟩ := F.flow.incoming t _ _ _ T f
  have eq : t=2*(t/2)+1 := by omega
  have a := F.axis _ _ _ _ (eq ▸ prev)
  unfold axisMove at a
  omega


theorem first_cap_branch_outside {h : Nat} {u p q : P} (F : Flow N) (H : 1≤h)
    (B : onlyExtreme N h) (f : free N (2*h) u p q) (cap : height q=3*(h:Int)) :
    q.1<(h:Int) ∨ q.2<(h:Int) := by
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
    (H : 1≤h) (B : onlyExtreme N h) (R : occupiedRear N h) (C : emptyCapEdges N h)
    {p q : P} (pCap : height p=3*(h:Int)) (qCap : height q=3*(h:Int))
    (pX : (h:Int)≤p.1) (pY : (h:Int)≤p.2)
    (qX : (h:Int)≤q.1) (qY : (h:Int)≤q.2) :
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

#print axioms first_cap_branch_outside
#print axioms no_interior_cap_edge

#print axioms extremal_base_of_only
#print axioms active_first_beyond_rear
#print axioms touched_stays
#print axioms all_free_beyond_rear
#print axioms no_even_axis_single
#print axioms relativeRoom_active
#print axioms relativeRoom_empty_base
#print axioms freshIncoming
#print axioms phaseUnit
#print axioms turn_propagates_unit
#print axioms axis_single_parent
#print axioms diag_offer_off_axis
#print axioms free_reaches_cone
#print axioms fresh_head_reaches_cone
#print axioms fresh_head_offer_guards

end NarrowLastSeven


namespace NarrowLastSeven

def shiftPoint (h : Nat) (p : P) : P := (p.1+h,p.2+h)
def shiftHistory (N : G) (h : Nat) : G := fun n p q =>
  N (2*h+n) (shiftPoint h p) (shiftPoint h q)
def roofPoint (h i : Nat) : P := ((i:Int),(h:Int)+((i:Int)+1)/2)
def onLeftRoof (h : Nat) (p : P) : Prop := p.2=(h:Int)+(p.1+1)/2

theorem pascal_pow_prefix (k m : Nat) (H : m<2^k) :
    pascal ((2:Nat)^k+m) (m:Int)=true := by
  induction k generalizing m with
  | zero =>
    have e : m=0 := by simp at H; omega
    subst m
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at H ⊢
    let b := m/2
    have bsmall : b<2^k := by omega
    have z := ih b bsmall
    rcases show m=2*b ∨ m=2*b+1 by omega with ev|od
    · have e₁ : 2^k*2 + m = 2*(2^k+b) := by omega
      have e₂ : (m:Int)=2*(b:Int) := by omega
      rw [e₁,e₂,(pascal_double _ _).1,z]
    · have e₁ : 2^k*2 + m = 2*(2^k+b)+1 := by omega
      have e₂ : (m:Int)=2*(b:Int)+1 := by omega
      rw [e₁,e₂,(pascal_double_succ _ _).2,z]

theorem edge_stays (F : Flow N) (t n : Nat) {p q : P} (T : 1≤t)
    (start : N t p q) : N (t+n) p q := by
  induction n with
  | zero => exact start
  | succ n ih => exact (F.nextNear (t+n) p q (by omega)).mpr (.inl ih)

theorem edge_stays_le (F : Flow N) {t t' : Nat} {p q : P} (T : 1≤t) (T' : t≤t')
    (start : N t p q) : N t' p q := by
  have e : t'=t+(t'-t) := by omega
  rw [e]
  exact edge_stays F t _ T start

theorem touched_at_roof_birth (F : Flow N) (k i : Nat) (I : i<2*2^k) :
    let h := (2:Nat)^k
    shiftHistory N h (i+1) (roofPoint h i) (roofPoint h (i+1)) := by
  let h := (2:Nat)^k
  change N (2*h+(i+1)) (shiftPoint h (roofPoint h i)) (shiftPoint h (roofPoint h (i+1)))
  change i<2*h at I
  let m := i/2
  have j : m<h := by omega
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

theorem roof_as_point {h : Nat} {p : P} (P : onLeftRoof h p) (x : 0≤p.1) :
    p=roofPoint h p.1.toNat := by
  rcases p with ⟨a,b⟩
  apply Prod.ext
  · exact (Int.toNat_of_nonneg x).symm
  · simp only [roofPoint,Int.toNat_of_nonneg x]
    exact P

theorem actual_left_roof_edges (F : Flow N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) p) (Q : onLeftRoof (2^k) q)
    (step : p.1=q.1+1 ∨ p.1=q.1-1) (P0 : 0≤p.1) (Q0 : 0≤q.1)
    (P1 : p.1≤(t:Int)) (Q1 : q.1≤(t:Int)) (T : t≤2*2^k) :
    shiftHistory N (2^k) t p q := by
  let h := (2:Nat)^k
  have hpos : 0<h := Nat.pow_pos (by decide)
  let i := p.1.toNat
  let j := q.1.toNat
  have xi : (i:Int)=p.1 := Int.toNat_of_nonneg P0
  have xj : (j:Int)=q.1 := Int.toNat_of_nonneg Q0
  change t≤2*h at T
  have pEq : p=roofPoint h i := roof_as_point P P0
  have qEq : q=roofPoint h j := roof_as_point Q Q0
  have eq : i=j+1 ∨ j=i+1 := by omega
  rcases eq with eq|eq
  · have a : j<2*h := by omega
    have e := touched_at_roof_birth F k j a
    rw [pEq,qEq,eq]
    exact F.edgeSym _ _ _ (edge_stays_le F (by omega) (by omega) e)
  · have a : i<2*h := by omega
    have e := touched_at_roof_birth F k i a
    rw [pEq,qEq,eq]
    exact edge_stays_le F (by omega) (by omega) e

theorem actual_right_roof_edges (F : Flow N) (S : reflectInvariant N) (k t : Nat) {p q : P}
    (P : onLeftRoof (2^k) (mirrorPoint p)) (Q : onLeftRoof (2^k) (mirrorPoint q))
    (step : p.2=q.2+1 ∨ p.2=q.2-1) (P0 : 0≤p.2) (Q0 : 0≤q.2)
    (P1 : p.2≤(t:Int)) (Q1 : q.2≤(t:Int)) (T : t≤2*2^k) :
    shiftHistory N (2^k) t p q := by
  have e := actual_left_roof_edges F k t P Q step P0 Q0 P1 Q1 T
  exact S _ _ _ e

theorem actual_shifted_no_capped_edge (F : PhaseRows N) (h t : Nat) (H : 1≤h)
    (B : onlyExtreme N h) (R : occupiedRear N h) (E : emptyCapEdges N h)
    {p q : P} (pCap : height p=(h:Int)) (qCap : height q=(h:Int))
    (px : 0≤p.1) (py : 0≤p.2) (qx : 0≤q.1) (qy : 0≤q.2) :
    ¬shiftHistory N h t p q := by
  apply no_interior_cap_edge F h t H B R E
  all_goals unfold height shiftPoint at *; omega

#print axioms pascal_pow_prefix
#print axioms edge_stays
#print axioms touched_at_roof_birth
#print axioms actual_left_roof_edges
#print axioms actual_right_roof_edges
#print axioms actual_shifted_no_capped_edge

end NarrowLastSeven


namespace NarrowLastSeven

def insideRoom (h : Nat) (p : P) : Prop :=
  (h:Int)<height p ∧ 2*p.2-p.1<2*(h:Int) ∧ 2*p.1-p.2<2*(h:Int)
def onLeftSide (h : Nat) (p : P) : Prop := 2*(h:Int)≤2*p.2-p.1
def nozzle (h t : Nat) (p q : P) : Prop :=
  ∃ m : Nat, 1≤m ∧ m<h ∧ t=2*m ∧
    p=(2*(m:Int),(h:Int)+m) ∧ q=(2*(m:Int)+1,(h:Int)+m-1)

theorem insideRoom_pos {h : Nat} {p : P} (r : insideRoom h p) :
    0<p.1 ∧ 0<p.2 := by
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
    0≤p.1 ∧ 0≤q.1 ∧ p.1≤(n:Int) ∧ q.1≤(n:Int) := by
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
  have pos : 0<h := Nat.pow_pos (by decide)
  have mS : (↑(h-1):Int)+1=(h:Int) := by omega
  have ph : shiftPoint h (roofPoint h 0)=evenTip ((↑(h-1):Int)+1) 0 := by
    rw [mS]
    simp [shiftPoint,roofPoint,evenTip] <;> omega
  have lit : pascal (h-1) 0=true := (pascal_succ_pow k 0).mpr ⟨Int.le_refl _,by omega⟩
  change N (2*h) (shiftPoint h (roofPoint h 0)) (south (shiftPoint h (roofPoint h 0)))
  rw [ph,show 2*h=2*(h-1)+2 by omega]
  exact (F.evenRow _ _ _).mpr (.inl ⟨lit,rfl⟩)

theorem free_left_enters_nozzle (F : PhaseRows N) (k n : Nat) {u p q : P}
    (T : n<2*2^k) (S : onLeftSide (2^k) p) (Q : insideRoom (2^k) q)
    (f : free N (2*2^k+n) u (shiftPoint (2^k) p) (shiftPoint (2^k) q)) :
    nozzle (2^k) n p q := by
  let h := (2:Nat)^k
  have hpos : 0<h := Nat.pow_pos (by decide)
  change n<2*h at T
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
  · have P0 : 0≤p.1 := by
      have p0 := (insideRoom_pos Q).1
      unfold diagMove axisMove at motion
      omega
    let i := p.1.toNat
    have pEq : p=roofPoint h i := roof_as_point on P0
    have px : (i:Int)=p.1 := Int.toNat_of_nonneg P0
    have time : i≤n := by
      rw [pEq] at ht
      simp only [roofPoint,height] at ht
      omega
    have uniq : ∀ v, N (2*h+n) (shiftPoint h (roofPoint h i)) v ↔ v=u := by
      rw [←pEq]
      exact f.2.1
    have exactTime : i=n := by
      by_cases ne : i=n
      · exact ne
      · have high : i<n := Nat.lt_of_le_of_ne time ne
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

#print axioms not_rail_jump
#print axioms left_base_neighbor
#print axioms free_left_enters_nozzle
end NarrowLastSeven


namespace NarrowLastSeven

theorem pascal_low_block (k a j : Nat) (A0 : a<2^k) (J0 : j<2^k) :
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
