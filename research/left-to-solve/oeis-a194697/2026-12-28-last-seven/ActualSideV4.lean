
import ActualAdapterV2
import DyadBootstrapV2
import NarrowSideInput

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

theorem actual_monotone {m n : Nat} (m0 : 0 < m) (b : m≤n) {p q : P}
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

theorem railEdgePresent {h i : Nat} (H : ∃ k : Nat, h=2^k) (hn : 0 < i) (hi : i≤2*h) :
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
      · have x := NarrowLast.wall_fire (NarrowLast.local_row h) j0 j1 (show -1≤NarrowLast.sl p by omega) hp gp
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

#print axioms catalogue_snapshots
#print axioms actual_reflection
#print axioms actual_seed
#print axioms railEdgePresent
#print axioms stock_side_snapshot
end Wider70SideStock
