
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
    (cap : height p≤6*(h:Int)) (left : inLeftSide h p) (notSame : ¬inLeftSide h v)
    (axis : axisMove v p) (off : p.1≠p.2) :
    (∃ i : Nat, i<h ∧ p=liftSide h (2*(i:Int),i)) ∨
    (∃ i : Nat, 0<i ∧ i≤h ∧ p=liftSide h (2*(i:Int)-1,i)) := by
  let i : Int := p.2-2*(h:Int)
  have u := axis
  simp only [axisMove,active, height,inLeftSide] at A cap left notSame u
  have limiting : 2*p.2-p.1 = 3*(h:Int) ∨ 2*p.2-p.1=3*(h:Int)+1 := by omega
  rcases limiting with l|l
  · have i0 : 0≤i := by unfold i; omega
    have iy : ((i.toNat:Nat):Int)=i := Int.toNat_of_nonneg i0
    refine .inl ⟨i.toNat,?_,?_⟩
    · unfold i at *; omega
    · simp only [liftSide,Prod.ext_iff,iy]; unfold i; omega
  · have i0 : 0<i := by unfold i; omega
    have iy : ((i.toNat:Nat):Int)=i := Int.toNat_of_nonneg (by omega)
    refine .inr ⟨i.toNat,?_,?_,?_⟩
    · omega
    · unfold i at *; omega
    · simp only [liftSide,Prod.ext_iff,iy]; unfold i; omega

structure SideSnapshot (N : G) (h : Nat) : Prop where
  copy : ∀ p q, N (2*h) p q → N (4*h) (liftSide h p) (liftSide h q)
  beforeBirth : ∀ u p q, free N (4*h-1) u (liftSide h p) (liftSide h q) →
    inLeftSide h (liftSide h p) → inLeftSide h (liftSide h q) → N (2*h) q p
  roofEven : ∀ i : Nat, i<h → touched N (4*h-1) (liftSide h (2*(i:Int),i))
  roofOdd : ∀ i : Nat, 0<i → i≤h → touched N (4*h-1) (liftSide h (2*(i:Int)-1,i))

def trappedAt (N : G) (h : Nat) : Prop :=
  ∀ u p q, active p → single N (2*h) p u → turn u p q →
  p ≠ ((h:Int),2*(h:Int)) → p ≠ (2*(h:Int),(h:Int)) →
    p.1≠q.1 ∧ p.2≠q.2 ∧ N (2*h) (p.1,q.2) (q.1,p.2)

theorem side_terminal_handoff (F : PhaseRows N) {h : Nat} (H : 0<h)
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

#print axioms lift_lower
#print axioms side_shift_turn
#print axioms side_entry_clock
#print axioms side_terminal_handoff

end NarrowLastSeven
