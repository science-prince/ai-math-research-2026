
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
