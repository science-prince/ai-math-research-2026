
namespace Wider70MovingFront
open NarrowRoomSimulation NarrowRoomWall Wider70QuietTail Wider70HalfRoom
open Wider70FoldedExact Wider70CappedRail Wider70MovingLine

theorem wall_is_ledge_of_coordinate {p q : P}
    (Px : 0≤p.1) (Qx : 0≤q.1) (above : 0≤psum p+psum q) :
    flatWalls p q ↔ infiniteLedge p q ∨ infiniteLedge q p := by
  have form (a b : P) (ax : 0≤a.1) (ab : 0≤psum a+psum b) :
      flatDirect a b ↔ infiniteLedge a b := by
    unfold flatDirect
    rw [←ledge_iff ax]
    constructor
    · rintro (F|R)
      · exact F
      · have s := rear_sum R
        omega
    · exact Or.inl
  unfold flatWalls
  rw [form p q Px above,form q p Qx (by omega)]

theorem near_seed_span {h k : Nat} {C D : History} (A : Shape h C) (B : Shape (h+k) D)
    {p q : P} (px : 0≤p.1) (qx : 0≤q.1) (ss : 0≤psum p+psum q) :
    normalRoom h C 0 p q ↔ normalRoom (h+k) D 0 (shiftSpan k p) (shiftSpan k q) := by
  have px2 : 0≤(shiftSpan k p).1 := by unfold shiftSpan; omega
  have qx2 : 0≤(shiftSpan k q).1 := by unfold shiftSpan; omega
  have ss2 : 0≤psum (shiftSpan k p)+psum (shiftSpan k q) := by simp only [shiftSpan,psum] at *; omega
  rw [(normalized_autonomous_room A).seed,(normalized_autonomous_room B).seed,
    wall_is_ledge_of_coordinate px qx ss,wall_is_ledge_of_coordinate px2 qx2 ss2,
    span_cap,span_cap,span_rim,span_rim,span_ledge,span_ledge]

theorem near_tracked_span {K L : Int} {h k n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D)
    (edges : ShiftSpanEdges k K L (normalRoom h C) (normalRoom (h+k) D) n)
    {p q : P} (px : 0≤p.1) (qx : 0≤q.1) (ss : 0≤psum p+psum q) :
    trackedOld K L h C n p q ↔ trackedOld K L (h+k) D (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  simp only [trackedOld,←near_seed_span A B px qx ss,←span_bandOld k edges]

def TrackedBlock {K L : Int} (h : Nat) (C : History) (n : Nat) (p q : P) : Prop :=
  (∃ s, UnitMove q s ∧ trackedOld K L h C n q s) ∨
    (diag p q ∧ trackedOld K L h C n (crossA p q) (crossB p q))

theorem tracked_block_span {h k n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D)
    (edges : ShiftSpanEdges k 24 50 (normalRoom h C) (normalRoom (h+k) D) n) (late : 160≤n)
    {p q : P} (win : pointWindow 24 50 n p) (move : UnitMove p q) :
    TrackedBlock (K:=24) (L:=50) h C n p q ↔
    TrackedBlock (K:=24) (L:=50) (h+k) D (n+2*k) (shiftSpan k p) (shiftSpan k q) := by
  have sourceBounds : (n:Int)-24≤p.1 ∧ ridge n-50≤psum p := by
    simp only [pointWindow,dx,ds] at win
    omega
  have large : 240≤ridge n := by unfold ridge; omega
  have Q : 0≤q.1 ∧ 1≤psum q := by
    simp only [UnitMove,psum] at *
    omega
  have next (v : P) (m : UnitMove q v) : 0≤v.1 ∧ 0≤psum q+psum v := by
    simp only [UnitMove,psum] at *
    omega
  have crossOld :
      trackedOld 24 50 h C n (crossA p q) (crossB p q) ↔
      trackedOld 24 50 (h+k) D (n+2*k) (crossA (shiftSpan k p) (shiftSpan k q)) (crossB (shiftSpan k p) (shiftSpan k q)) := by
    rw [span_crossA,span_crossB]
    apply near_tracked_span A B edges
    · simpa only [crossA] using Q.1
    · simp only [crossB]; omega
    · simp only [crossA,crossB,psum] at *; omega
  unfold TrackedBlock
  simp only [span_diag,crossOld]
  constructor
  · rintro (⟨v,m,U⟩|X)
    · have oldV := near_tracked_span A B edges Q.1 (next v m).1 (next v m).2
      exact .inl ⟨shiftSpan k v,(span_unit k q v).mpr m,oldV.mp U⟩
    · exact .inr X
  · rintro (⟨v,m,U⟩|X)
    · have mm := (span_unit k q (backSpan k v)).mp (by simpa only [span_back] using m)
      have oldV := near_tracked_span A B edges Q.1 (next _ mm).1 (next _ mm).2
      exact .inl ⟨backSpan k v,mm,oldV.mpr (by simpa only [span_back] using U)⟩
    · exact .inr X

def EndDanger (n : Nat) (p : P) : Prop := 2*(p.1-p.2)<((n+1:Nat):Int)

def TrackedGuard (h : Nat) (C : History) (n : Nat) : Prop :=
  ∀ p u q, pointWindow 24 50 n p → freshHead (core h) (normalRoom h C) n p u →
   cap h q → turn u p q → EndDanger n q → TrackedBlock (K:=24) (L:=50) h C n p q

theorem span_danger (k n : Nat) (p : P) : EndDanger (n+2*k) (shiftSpan k p) ↔ EndDanger n p := by
  simp only [EndDanger,shiftSpan]
  omega

theorem tracked_guard_span {h k n : Nat} {C D : History}
    (A : Shape h C) (B : Shape (h+k) D) (N : n≤2*h) (late : 160≤n)
    (edges : ShiftSpanEdges k 24 50 (normalRoom h C) (normalRoom (h+k) D) n)
    (heads : ShiftSpanHeads k 24 50 (core h) (core (h+k)) (normalRoom h C) (normalRoom (h+k) D) n) :
    TrackedGuard h C n ↔ TrackedGuard (h+k) D (n+2*k) := by
  constructor
  · intro guard p u q inP hP c t danger
    have win₀ : pointWindow 24 50 n (backSpan k p) :=
      (span_point k).mp (by simpa only [span_back] using inP)
    have head₀ := (heads (backSpan k p) (backSpan k u) win₀).mpr (by simpa only [span_back] using hP)
    have cap₀ := (span_cap k h (backSpan k q)).mp (by simpa only [span_back] using c)
    have turn₀ := (span_turn k (backSpan k u) (backSpan k p) (backSpan k q)).mp (by simpa only [span_back] using t)
    have danger₀ := (span_danger k n (backSpan k q)).mp (by simpa only [span_back] using danger)
    have move₀ := (actual_offer_speed A N _ _ _ head₀ turn₀).1
    have block₀ := guard _ _ _ win₀ head₀ cap₀ turn₀ danger₀
    have block := (tracked_block_span A B edges late win₀ move₀).mp block₀
    simpa only [span_back] using block
  · intro guard p u q win hh cp mv gg
    have move := (actual_offer_speed A N _ _ _ hh mv).1
    apply (tracked_block_span A B edges late win move).mpr
    exact guard _ _ _ ((span_point k).mpr win) ((heads p u win).mp hh)
      ((span_cap k h q).mpr cp) ((span_turn k u p q).mpr mv) ((span_danger k n q).mpr gg)

#print axioms Wider70MovingFront.tracked_block_span
#print axioms Wider70MovingFront.tracked_guard_span
end Wider70MovingFront
