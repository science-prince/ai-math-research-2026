import ExactLegacyBridgeV4

/- The already accepted top-two-row input of A194697's original R1 is
   replayed via the available phase/Pascal/roof lemmas. Credit for the
   original H2 argument belongs to @yxchen-leo. This is not a new H2 claim. -/
namespace Wider70CatalogueFinish
open OMA.S_oeis_a194697 NarrowLastSeven Wider70Stock
set_option maxHeartbeats 900000 in
theorem accepted_top_rows_from_phase : OMA.R_oeis_a194697_R1.H2 := by
  intro k
  dsimp only
  let h : Nat := 2^k
  let b : Int := h
  let t : Nat := 2^(k+1)-1
  let a : Nat := h-1
  have pos : 0 < h := Nat.pow_pos (by decide)
  have hb : 0 < b := by
    change (0:Int) < (h:Int)
    omega
  have time : t+1=2*h := by unfold t h; rw [Nat.pow_succ]; have d : 0 < (2:Nat)^k := Nat.pow_pos (by decide); omega
  have et : 2*a+2=2*h := by unfold a; omega
  have ea : (a:Int)+1=b := by unfold a b; omega
  have P (j : Int) : pascal a j=true ↔ 0 ≤ j ∧ j < b := pascal_succ_pow k j
  have lit0 : pascal a 0=true := (P 0).mpr ⟨Int.le_refl _,hb⟩
  have lit1 : pascal a (b-1)=true := (P _).mpr ⟨by omega,by omega⟩
  have dark0 : ¬pascal a (0-1)=true := fun z=>by have n:0 ≤ (0:Int)-1 := ((P _).mp z).1; omega
  have dark1 : ¬pascal a b=true := fun z=>lt_irrefl _ ((P _).mp z).2
  have leftX : evenTip ((a:Int)+1) 0=(b,2*b) := by
    rw [ea]
    exact Prod.ext (by change b+0=b; omega) (by change 2*b-0=2*b; omega)
  have rightX : evenTip ((a:Int)+1) b=(2*b,b) := by
    rw [ea]
    exact Prod.ext (by change b+b=2*b; omega) (by change 2*b-b=b; omega)
  have leftN : neighbors (DyadicTopTwo.narrowGraph t) (b,2*b) = {(b,2*b-1)} := by
    apply (same_single t _ _).mp
    rw [time]
    intro w
    have e := actual_flow.evenRow a 0 w
    rw [et,leftX] at e
    simpa only [lit0,true_and,dark0,Bool.false_eq_true,false_and,or_false,south] using e
  have rightN : neighbors (DyadicTopTwo.narrowGraph t) (2*b,b) = {(2*b-1,b)} := by
    apply (same_single t _ _).mp
    rw [time]
    intro w
    have e := actual_flow.evenRow a b w
    rw [et,rightX] at e
    simpa only [lit1,true_and,dark1,Bool.false_eq_true,false_and,false_or,west] using e
  refine ⟨rightN,leftN,?_,?_⟩
  · intro p q e
    have pq := (actual_succ t p q).mpr e
    rw [time] at pq
    have qp := actual_flow.edgeSym _ _ _ pq
    have hp := actual_flow.heightBound _ _ _ pq
    have hq := actual_flow.heightBound _ _ _ qp
    have C : ceiling (2*h)=3*b := by unfold ceiling b; push_cast; omega
    rw [C] at hp hq
    have border : ¬(height p=3*b ∧ height q=3*b) :=
      fun z=>(original_dyadic_empty_cap_edges actual_flow k) p q z.1 z.2 pq
    unfold height at hp hq border
    exact ⟨hp,by omega⟩
  · intro p A lo hi
    have ac : active p := by simpa only [active,narrowActive,decide_eq_true_eq] using A
    obtain ⟨u,e⟩ := original_dyadic_rear actual_flow k p ac lo hi
    have atStage := e
    rw [←time] at atStage
    exact ⟨u,(actual_succ t p u).mp atStage⟩

theorem original_full_from_legacy_inputs
    (j : OMA.R_oeis_a194433_R1_H1_R1.H1)
    (d : OMA.R_oeis_a194433_R1_H1_R1.H2)
    (s : OMA.R_oeis_a194433_R1_H1_R1.H3)
    (c : OMA.R_oeis_a194433_R1_H1_R1.H4) :
    type_of% @OMA.S_oeis_a194697.main :=
  OMA.R_oeis_a194697_R1.main (Wider70ExactLegacy.original_from_legacy_inputs j d s c)
    accepted_top_rows_from_phase

#print axioms accepted_top_rows_from_phase
#print axioms original_full_from_legacy_inputs
end Wider70CatalogueFinish
