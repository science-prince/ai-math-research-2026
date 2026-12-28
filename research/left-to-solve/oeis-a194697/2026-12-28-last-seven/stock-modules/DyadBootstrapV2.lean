import ConcreteRoomV1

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

theorem trapped_implies_onlyExtreme {N : G} {h : Nat} (D : trappedAt N h) :
    onlyExtreme N h := by
  intro u p q f
  by_cases r : p=((h:Int),2*(h:Int))
  · exact .inl r
  · by_cases s : p=(2*(h:Int),(h:Int))
    · exact .inr s
    · exact False.elim (f.2.2.2.2 (D _ _ _ f.1 f.2.1 f.2.2.1 r s))

theorem first_dyad_extreme {N : G} (F : Flow N) (B : seedTipModel N) : onlyExtreme N 1 := by
  intro u p q f
  obtain ⟨w,g⟩ := F.incoming 1 u p q (by decide) f
  obtain ⟨rfl,rfl⟩ := B _ _ _ g
  have e := (branch_NE (1,1) p).mp g.2.2.1
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact .inr (Prod.ext x y)
  · exact .inl (Prod.ext x y)

theorem room_width_one_quiet {C : G} (W : NarrowRoomWall.Shape 1 C) :
    ∀ p u, ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere C 2 p u := by
  have none : ∀ n, n≤2 → ∀ p u,
      ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere C n p u := by
    intro n
    induction n with
    | zero =>
      intro _ p u f
      exact Nat.lt_irrefl 0 f.2.1
    | succ n ih =>
      intro T p u f
      have Z (x y : P) : ¬NarrowRoomSimulation.modelAdded NarrowRoomSimulation.everywhere C
          (NarrowRoomWall.jets 1) n x y := by
        intro a
        rcases a.1.1 with ⟨v,hd,_⟩|j
        · exact ih (by omega) x v hd
        · rcases j with ⟨r,lo,hi,_,_,_⟩|⟨r,lo,hi,_,_,_⟩ <;> omega
      have e := (f.2.2.2 u).mpr rfl
      have old := ((W.step n (by omega) p u).mp e).resolve_right (fun j=>j.elim (Z p u) (Z u p))
      exact f.2.2.1 ⟨u,old⟩
  exact none 2 (by decide)

theorem next_dyad_only_extreme {N : G} {C : G} (F : PhaseRows N) (S : reflectInvariant N)
    (k : Nat) (B : onlyExtreme N (2^k)) (R : occupiedRear N (2^k)) (E : emptyCapEdges N (2^k))
    (side : SideSnapshot N (2^k)) (Shape : NarrowRoomWall.Shape (2^k) C)
    (quiet : ∀ p u, ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere C (2*2^k) p u) :
    onlyExtreme N (2^(k+1)) := by
  let h := (2:Nat)^k
  have hp : 0<h := Nat.pow_pos (by decide)
  have pow : (2:Nat)^(k+1)=2*h := by rw [Nat.pow_succ]; omega
  rw [pow]
  intro u p q f
  have ff : free N (4*h) u p q := by rwa [show 4*h=2*(2*h) by omega]
  have ff' : free N ((4*h-1)+1) u p q := by rwa [show 4*h-1+1=4*h by omega]
  have off := no_even_axis_single F S (by omega) (by omega) ff'
  by_cases l : inLeftSide (h:Int) p
  · have e := side_terminal_handoff F hp side (onlyExtreme_implies_trapped B) ff off l
    refine .inl (e.trans ?_)
    apply Prod.ext <;> simp only [Int.natCast_mul] <;> omega
  · by_cases r : inLeftSide (h:Int) (mirrorPoint p)
    · have rr := reflect_valid_free F.flow S (free_parent_ne F (by omega) ff) ff
      have off' : (mirrorPoint p).1≠(mirrorPoint p).2 := off.symm
      have e := side_terminal_handoff F hp side (onlyExtreme_implies_trapped B) rr off' r
      have out : p=(4*(h:Int),2*(h:Int)) :=
        (mirror_involution p).symm.trans (congrArg mirrorPoint e)
      refine .inr (out.trans ?_)
      apply Prod.ext <;> simp only [Int.natCast_mul] <;> omega
    · have rel : free N (2*h+(2*h-1+1)) u p q := by
        rwa [show 2*h+(2*h-1+1)=4*h by omega]
      have above := all_free_beyond_rear F h (2*h-1) (by omega) B R rel
      have room : NarrowRoomLocal.I h (NarrowRoomConcrete.drop h p) := by
        simp only [NarrowRoomLocal.I,NarrowObliqueGuard.room,NarrowObliqueGuard.ht,
          NarrowRoomConcrete.drop,inLeftSide,mirrorPoint,height] at * 
        omega
      have Tf : free N (4*2^k) u (shiftPoint h (NarrowRoomConcrete.drop h p))
          (shiftPoint h (NarrowRoomConcrete.drop h q)) := by
        rw [NarrowRoomConcrete.shift_drop,NarrowRoomConcrete.shift_drop]
        exact ff
      exact False.elim ((NarrowRoomConcrete.empty_oblique_room_excludes_all_middle_sources F S k B R E Shape quiet Tf) room)

theorem all_dyadic_traps {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (seed : seedTipModel N) (R : ∀ k : Nat, occupiedRear N (2^k))
    (E : ∀ k : Nat, emptyCapEdges N (2^k)) (side : ∀ k : Nat, SideSnapshot N (2^k))
    (C : Nat→G) (shape : ∀ k, NarrowRoomWall.Shape (2^k) (C k))
    (quiet : ∀ k : Nat, 1≤k → ∀ p u,
      ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere (C k) (2*2^k) p u) :
    ∀ k : Nat, trappedAt N (2^k) := by
  intro k
  induction k with
  | zero => exact onlyExtreme_implies_trapped (first_dyad_extreme F.flow seed)
  | succ k ih =>
    have q : ∀ p u, ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere (C k) (2*2^k) p u := by
      cases k with
      | zero => exact room_width_one_quiet (shape 0)
      | succ k => exact quiet (k+1) (by omega)
    exact onlyExtreme_implies_trapped
      (next_dyad_only_extreme F S k (trapped_implies_onlyExtreme ih) (R k) (E k) (side k) (shape k) q)

#print axioms turn_ne_backward
#print axioms onlyExtreme_implies_trapped
#print axioms trapped_implies_onlyExtreme
#print axioms first_dyad_extreme
#print axioms room_width_one_quiet
#print axioms next_dyad_only_extreme
#print axioms all_dyadic_traps
end NarrowLastSeven


namespace NarrowLastSeven

theorem original_dyadic_rear (F : Flow N) (k : Nat) : occupiedRear N (2^k) := by
  let h : Nat := 2^k
  let a := h-1
  have pos : 0<h := Nat.pow_pos (by decide)
  have hA : (a:Int)+1=(h:Int) := by omega
  have te : 2*h=2*a+2 := by omega
  have to : 2*h-1=2*a+1 := by omega
  intro p act near cap
  let j := p.1-(h:Int)
  have hJ : ∀ {i : Int}, 0≤i → i<(h:Int) → pascal a i=true :=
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
    have r : 0≤j ∧ j<(h:Int) := by
      have v : active (oddTip (a:Int) j) := p0 ▸ act
      simp only [active,oddTip] at v
      omega
    have prev : N (2*a+1) p (west (south p)) := by
      rw [p0]
      exact (F.oddRow a j _).mpr ⟨hJ r.1 r.2,rfl⟩
    exact ⟨_,edge_stays_le F (by omega) (by omega) prev⟩

theorem original_dyadic_empty_cap_edges (F : Flow N) (k : Nat) : emptyCapEdges N (2^k) := by
  let h : Nat := 2^k
  let a := h-1
  have pos : 0<h := Nat.pow_pos (by decide)
  have hA : (a:Int)+1=(h:Int) := by omega
  have te : 2*h=2*a+2 := by omega
  intro p q hp hq e
  let j := p.1-(h:Int)
  have p0 : p=evenTip ((a:Int)+1) j := by
    rw [hA]
    exact top_even _ _ hp
  rw [te,p0] at e
  rcases (F.evenRow a j q).mp e with ⟨_,rfl⟩|⟨_,rfl⟩
  all_goals simp only [height,evenTip,west,south] at hq; omega

theorem final_dyadic_freezes_from_native_inputs {N : G} (F : PhaseRows N) (S : reflectInvariant N)
    (seed : seedTipModel N) (side : ∀ k : Nat, SideSnapshot N (2^k))
    (C : Nat→G) (shape : ∀ k, NarrowRoomWall.Shape (2^k) (C k))
    (quiet : ∀ k : Nat, 1≤k → ∀ p u,
      ¬NarrowRoomSimulation.freshHead NarrowRoomSimulation.everywhere (C k) (2*2^k) p u) :
    ∀ k : Nat, trappedAt N (2^k) :=
  all_dyadic_traps F S seed (original_dyadic_rear F.flow)
    (original_dyadic_empty_cap_edges F.flow) side C shape quiet

#print axioms original_dyadic_rear
#print axioms original_dyadic_empty_cap_edges
#print axioms final_dyadic_freezes_from_native_inputs
end NarrowLastSeven
