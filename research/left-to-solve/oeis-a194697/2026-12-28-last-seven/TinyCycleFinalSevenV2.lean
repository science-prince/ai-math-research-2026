import MovingFrontV7

namespace Wider70TinyLeadingCycle
open NarrowRoomSimulation NarrowRoomWall Wider70HalfRoom Wider70CappedRail
open Wider70MovingFront

def front (n : Nat) (x y : Int) : P := ((n:Int)+x, ((n/2:Nat):Int)+y)
def landing (n : Nat) : P := front n 1 (-1)

def tinyHead (n : Nat) (p u : P) : Prop :=
  (n%4=3 ∧ p=front n 0 (-1) ∧ u=front n (-1) 0) ∨
  (4≤n ∧ n%4=0 ∧ p=front n 0 (-2) ∧ u=front n (-1) (-2))

def tinyIncoming (n : Nat) (p : P) : Prop :=
  (2≤n ∧ n%2=0 ∧ p=front n 0 0) ∨
  (n%4=3 ∧ p=front n 0 (-1)) ∨
  (4≤n ∧ n%4=0 ∧ p=front n 0 (-2))

def tinyOffer (n : Nat) (p q : P) : Prop := tinyIncoming n p ∧ q=landing n

theorem flatJet_record (n : Nat) (p q : P) :
    flatJets n p q ↔ 2≤n ∧ n%2=0 ∧ p=front n 0 0 ∧ q=landing n := by
  constructor
  · rintro ⟨m,lo,t,rfl,rfl⟩
    simp only [front,landing,Prod.mk.injEq]
    omega
  · rintro ⟨_,_,rfl,rfl⟩
    refine ⟨n/2,by omega,by omega,?_ ,?_⟩
    all_goals simp only [landing,front,Prod.mk.injEq]
    all_goals omega

theorem axial_tiny_turn {n : Nat} {q : P} (phase : n%4=3)
    (w : edgeWindow 0 2 (n+1) (front n 0 (-1)) q) :
    turn (front n (-1) 0) (front n 0 (-1)) q ↔ q=landing n := by
  rcases q with ⟨x,y⟩
  simp only [edgeWindow,dx,ds,ridge,psum,front] at w
  have dx0 : ((n:Int)+0)-((n:Int)+(-1)) ≠ 0 := by omega
  have dy0 : (((n/2:Nat):Int)+(-1))-(((n/2:Nat):Int)+0) ≠ 0 := by omega
  simp only [turn,dxdy,front,landing,dx0,dy0,if_false,Prod.mk.injEq]
  omega

theorem diagonal_tiny_turn {n : Nat} {q : P} (phase : n%4=0)
    (w : edgeWindow 0 2 (n+1) (front n 0 (-2)) q) :
    turn (front n (-1) (-2)) (front n 0 (-2)) q ↔ q=landing n := by
  rcases q with ⟨x,y⟩
  simp only [edgeWindow,dx,ds,ridge,psum,front] at w
  have dx0 : ((n:Int)+0)-((n:Int)+(-1)) ≠ 0 := by omega
  have dy0 : (((n/2:Nat):Int)+(-2))-(((n/2:Nat):Int)+(-2)) = 0 := by omega
  simp only [turn,dxdy,front,landing,dx0,dy0,if_false,if_true,Prod.mk.injEq]
  omega

theorem stamp_in_window {n : Nat} {p u : P} (H : tinyHead n p u) :
    pointWindow 0 2 n p := by
  rcases H with ⟨E,rfl,_⟩|⟨_,E,rfl,_⟩ <;>
    simp only [pointWindow,dx,ds,ridge,psum,front] <;> omega

theorem actual_tiny_raw {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    (heads : ∀ p u, pointWindow 0 2 n p →
      (freshHead (core h) (normalRoom h C) n p u ↔ tinyHead n p u))
    (p q : P) (win : edgeWindow 0 2 (n+1) p q) :
    raw (core h) (normalRoom h C) flatJets n p q ↔ tinyOffer n p q := by
  rw [band_raw_exact (actual_offer_speed W N) p q win]
  unfold bandRaw tinyOffer tinyIncoming
  rw [flatJet_record]
  constructor
  · rintro (⟨wp,u,H,T⟩|⟨size,even,P,Q⟩)
    · rcases (heads p u wp).mp H with ⟨ph,rfl,rfl⟩|⟨lo,ph,rfl,rfl⟩
      · exact ⟨.inr (.inl ⟨ph,rfl⟩),(axial_tiny_turn ph win).mp T⟩
      · exact ⟨.inr (.inr ⟨lo,ph,rfl⟩),(diagonal_tiny_turn ph win).mp T⟩
    · exact ⟨.inl ⟨size,even,P⟩,Q⟩
  · rintro ⟨(⟨lo,even,P⟩|⟨ph,rfl⟩|⟨lo,ph,rfl⟩),Q⟩
    · exact .inr ⟨lo,even,P,Q⟩
    · have H : tinyHead n (front n 0 (-1)) (front n (-1) 0) := .inl ⟨ph,rfl,rfl⟩
      have w := stamp_in_window H
      exact .inl ⟨w,_,(heads _ _ w).mpr H,(axial_tiny_turn ph win).mpr Q⟩
    · have H : tinyHead n (front n 0 (-2)) (front n (-1) (-2)) := .inr ⟨lo,ph,rfl,rfl⟩
      have w := stamp_in_window H
      exact .inl ⟨w,_,(heads _ _ w).mpr H,(diagonal_tiny_turn ph win).mpr Q⟩

theorem tiny_geometry {n : Nat} {p q : P} (R : tinyOffer n p q) :
    2≤n ∧ p.1=(n:Int) ∧ q.1=(n:Int)+1 ∧ UnitMove p q ∧ edgeWindow 0 2 (n+1) p q := by
  rcases R with ⟨⟨lo,even,rfl⟩|⟨odd,rfl⟩|⟨lo,mod,rfl⟩,rfl⟩ <;>
    simp only [UnitMove,edgeWindow,dx,ds,psum,ridge,landing,front] <;>
    (repeat' apply And.intro) <;> first | trivial | omega

theorem tiny_offer_core {h n : Nat} {p q : P} (H : n+1≤2*h-7) (R : tinyOffer n p q) :
    core h p ∧ core h q := by
  rcases R with ⟨⟨lo,even,rfl⟩|⟨odd,rfl⟩|⟨lo,mod,rfl⟩,rfl⟩ <;>
    simp only [core,landing,front] <;> omega

theorem tiny_wall_exclusion {n : Nat} {p q : P} (R : tinyOffer n p q) :
    ¬infiniteLedge p q ∧ ¬infiniteLedge q p ∧
    ¬infiniteLedge (crossA p q) (crossB p q) ∧ ¬infiniteLedge (crossB p q) (crossA p q) := by
  rcases R with ⟨⟨lo,even,rfl⟩|⟨odd,rfl⟩|⟨lo,mod,rfl⟩,rfl⟩ <;>
    simp only [infiniteLedge,crossA,crossB,landing,front] <;> omega

theorem crosses_unit {p q : P} (U : UnitMove p q) : UnitMove (crossA p q) (crossB p q) := by
  simp only [UnitMove,crossA,crossB] at *
  omega

theorem tiny_no_cross_offer {n : Nat} {p q : P} (R : tinyOffer n p q) (D : diag p q) :
    ¬tinyOffer n (crossA p q) (crossB p q) ∧ ¬tinyOffer n (crossB p q) (crossA p q) := by
  obtain ⟨_, px,qx,_,_⟩ := tiny_geometry R
  constructor
  · intro J
    have bad := (tiny_geometry J).2.1
    simp only [crossA] at bad
    omega
  · intro J
    have z := J.2.trans R.2.symm
    have y := congrArg (fun a : P=>a.2) z
    change p.2=q.2 at y
    exact D.2 y

theorem new_window_sees_seed {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    {p q : P} (win : edgeWindow 0 2 (n+1) p q) :
    normalRoom h C n p q ↔ normalRoom h C 0 p q := by
  constructor
  · intro E
    classical
    by_cases seed : normalRoom h C 0 p q
    · exact seed
    · exfalso
      have ⟨A,B⟩ := actual_dynamic_envelope W N E seed
      simp only [envelope] at A B
      simp only [edgeWindow,dx] at win
      omega
  · exact normal_seed_persist W N

theorem nonledge_seed_absent {h n : Nat} {C : History} (W : Shape h C)
    (lo : 2≤n) {p q : P} (win : edgeWindow 0 2 (n+1) p q) (U : UnitMove p q)
    (A : ¬infiniteLedge p q) (B : ¬infiniteLedge q p) :
    ¬normalRoom h C 0 p q := by
  intro seed
  have walls := ((normalized_autonomous_room W).seed p q).mp seed
  have large : 4≤ridge (n+1) := by unfold ridge; omega
  have w := (band_walls_are_ledge win U (by omega) large).mp walls.2.2.2
  exact w.elim A B

theorem tiny_survives {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    (heads : ∀ p u, pointWindow 0 2 n p →
      (freshHead (core h) (normalRoom h C) n p u ↔ tinyHead n p u))
    {p q : P} (R : tinyOffer n p q) :
    modelAdded (core h) (normalRoom h C) flatJets n p q ∧
    ¬normalRoom h C 0 p q ∧ ¬normalRoom h C 0 q p := by
  obtain ⟨lo,_,_,U,win⟩ := tiny_geometry R
  obtain ⟨L,Rg,XL,XR⟩ := tiny_wall_exclusion R
  have no := nonledge_seed_absent W lo win U L Rg
  have nor := nonledge_seed_absent W lo (edge_window_flip win) (unit_flip U) Rg L
  have xw := edge_window_cross win
  have noX := nonledge_seed_absent W lo xw (crosses_unit U) XL XR
  refine ⟨⟨⟨(actual_tiny_raw W N heads p q win).mpr R,?_,?_⟩,?_⟩,no,nor⟩
  · exact fun e=>no ((new_window_sees_seed W N win).mp e)
  · rintro ⟨_,e⟩
    exact noX ((new_window_sees_seed W N xw).mp e)
  · rintro ⟨D,clash|clash⟩
    · exact (tiny_no_cross_offer R D).1 ((actual_tiny_raw W N heads _ _ xw).mp clash.1)
    · exact (tiny_no_cross_offer R D).2
        ((actual_tiny_raw W N heads _ _ (edge_window_flip xw)).mp clash.1)

theorem tiny_next_dynamic {h n : Nat} {C : History} (W : Shape h C) (Hh : n+1≤2*h-7)
    (heads : ∀ p u, pointWindow 0 2 n p →
      (freshHead (core h) (normalRoom h C) n p u ↔ tinyHead n p u))
    {p q : P} (win : edgeWindow 0 2 (n+1) p q) :
    (normalRoom h C (n+1) p q ∧ ¬normalRoom h C 0 p q) ↔
      (tinyOffer n p q ∨ tinyOffer n q p) := by
  have N : n<2*h := by omega
  have Step := (normalized_autonomous_room W).step n N p q
  constructor
  · rintro ⟨E,no⟩
    rcases Step.mp E with ⟨_,_,old|D|D⟩
    · exact (no ((new_window_sees_seed W (by omega) win).mp old)).elim
    · exact .inl ((actual_tiny_raw W (by omega) heads _ _ win).mp D.1.1)
    · exact .inr ((actual_tiny_raw W (by omega) heads _ _ (edge_window_flip win)).mp D.1.1)
  · rintro (A|B)
    · have cap := tiny_offer_core Hh A
      obtain ⟨born,no,_⟩ := tiny_survives W (by omega) heads A
      exact ⟨Step.mpr ⟨core_cap cap.1,core_cap cap.2,.inr (.inl born)⟩,no⟩
    · have cap := tiny_offer_core Hh B
      obtain ⟨born,_,no⟩ := tiny_survives W (by omega) heads B
      exact ⟨Step.mpr ⟨core_cap cap.2,core_cap cap.1,.inr (.inr born)⟩,no⟩

theorem flat_wall_address {p q : P} (F : flatWalls p q) :
    p.2=(p.1+1)/2 ∨ p.1+p.2=(-1) ∨ p.1+p.2=0 := by
  rcases F with (⟨i,rfl,rfl⟩|⟨i,rfl,rfl|rfl⟩)|(⟨i,rfl,rfl⟩|⟨i,rfl,rfl|rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl (by simp only [flatRear]; omega))
  · exact .inr (.inl (by simp only [flatRear]; omega))
  · exact .inl rfl
  · exact .inr (.inr (by simp only [flatRight]; omega))
  · exact .inr (.inr (by simp only [flatUp]; omega))

theorem landing_no_seed {h n : Nat} {C : History} (W : Shape h C) (lo : 2≤n)
    (q : P) : ¬normalRoom h C 0 (landing n) q := by
  intro E
  have A := flat_wall_address (((normalized_autonomous_room W).seed (landing n) q).mp E).2.2.2
  simp only [landing,front] at A
  omega

theorem landing_not_old {h n : Nat} {C : History} (W : Shape h C) (N : n≤2*h)
    (lo : 2≤n) : ¬meets (normalRoom h C) n (landing n) := by
  rintro ⟨q,E⟩
  have D := (actual_dynamic_envelope W N E (landing_no_seed W lo q)).1
  simp only [landing,front,envelope] at D
  omega

theorem from_even_jet_stamp {n : Nat} (phase : n%4=2) :
    tinyHead (n+1) (landing n) (front n 0 0) := by
  refine .inl ⟨by omega,?_ ,?_⟩
  all_goals simp only [landing,front,Prod.mk.injEq]
  all_goals omega

theorem from_odd_axial_stamp {n : Nat} (phase : n%4=3) :
    tinyHead (n+1) (landing n) (front n 0 (-1)) := by
  refine .inr ⟨by omega,by omega,?_ ,?_⟩
  all_goals simp only [landing,front,Prod.mk.injEq]
  all_goals omega

theorem jet_source_unique {n : Nat} (A : n%4=2) {v : P} (V : tinyIncoming n v) :
    v=front n 0 0 := by
  rcases V with ⟨_,_,E⟩|⟨P,_⟩|⟨_,P,_⟩
  · exact E
  · omega
  · omega

theorem axial_source_unique {n : Nat} (A : n%4=3) {v : P} (V : tinyIncoming n v) :
    v=front n 0 (-1) := by
  rcases V with ⟨_,P,_⟩|⟨_,E⟩|⟨_,P,_⟩
  · omega
  · exact E
  · omega

theorem stamp_is_unique_offer {n : Nat} {p u : P} :
    tinyHead (n+1) p u ↔ tinyOffer n u p ∧ ∀ v, tinyOffer n v p → v=u := by
  constructor
  · rintro (⟨ph,rfl,rfl⟩|⟨_,ph,rfl,rfl⟩)
    · have phase : n%4=2 := by omega
      have P : front (n+1) 0 (-1)=landing n := by
        simp only [landing,front,Prod.mk.injEq]
        omega
      have U : front (n+1) (-1) 0=front n 0 0 := by
        simp only [front,Prod.mk.injEq]
        omega
      rw [P,U]
      exact ⟨⟨.inl ⟨by omega,by omega,rfl⟩,rfl⟩,fun _ R=>jet_source_unique phase R.1⟩
    · have phase : n%4=3 := by omega
      have P : front (n+1) 0 (-2)=landing n := by
        simp only [landing,front,Prod.mk.injEq]
        omega
      have U : front (n+1) (-1) (-2)=front n 0 (-1) := by
        simp only [front,Prod.mk.injEq]
        omega
      rw [P,U]
      exact ⟨⟨.inr (.inl ⟨phase,rfl⟩),rfl⟩,fun _ R=>axial_source_unique phase R.1⟩
  · rintro ⟨⟨⟨lo,even,rfl⟩|⟨ph,rfl⟩|⟨lo,ph,rfl⟩,rfl⟩,unique⟩
    · by_cases m : n%4=2
      · exact from_even_jet_stamp m
      · have B : tinyOffer n (front n 0 (-2)) (landing n) :=
          ⟨.inr (.inr ⟨by omega,by omega,rfl⟩),rfl⟩
        have y := congrArg Prod.snd (unique _ B)
        simp only [front] at y
        omega
    · exact from_odd_axial_stamp ph
    · have B : tinyOffer n (front n 0 0) (landing n) :=
        ⟨.inl ⟨by omega,by omega,rfl⟩,rfl⟩
      have y := congrArg Prod.snd (unique _ B)
      simp only [front] at y
      omega

theorem tiny_next_head {h n : Nat} {C : History} (W : Shape h C) (Hh : n+1≤2*h-7)
    (heads : ∀ p u, pointWindow 0 2 n p →
      (freshHead (core h) (normalRoom h C) n p u ↔ tinyHead n p u))
    {p u : P} (win : pointWindow 0 2 (n+1) p) :
    freshHead (core h) (normalRoom h C) (n+1) p u ↔ tinyHead (n+1) p u := by
  have N : n<2*h := by omega
  constructor
  · intro F
    have edge := (F.2.2.2 u).mpr rfl
    have E := window_incident win (normal_unit W (by omega) edge)
    have born := guard_head_birth W N F
    have R : tinyOffer n u p :=
      (actual_tiny_raw W (by omega) heads u p (edge_window_flip E)).mp born.1.1
    refine stamp_is_unique_offer.mpr ⟨R,fun v V=>?_⟩
    have EV := edge_window_flip (tiny_geometry V).2.2.2.2
    exact (F.2.2.2 v).mp ((tiny_next_dynamic W Hh heads EV).mpr (.inr V)).1
  · intro stamp
    obtain ⟨R,unique⟩ := stamp_is_unique_offer.mp stamp
    have ppos : p.1=(n:Int)+1 := (tiny_geometry R).2.2.1
    have z := R.2
    have lo := (tiny_geometry R).1
    have notOld : ¬meets (normalRoom h C) n p := by rw [z]; exact landing_not_old W (by omega) lo
    have noSeed (v : P) : ¬normalRoom h C 0 p v := by rw [z]; exact landing_no_seed W lo v
    refine ⟨(tiny_offer_core Hh R).2,by omega,by simpa only [Nat.add_sub_cancel] using notOld,?_⟩
    intro v
    constructor
    · intro edge
      have EV := window_incident win (normal_unit W (by omega) edge)
      rcases (tiny_next_dynamic W Hh heads EV).mp ⟨edge,noSeed v⟩ with D|V
      · have bad := (tiny_geometry D).2.1
        omega
      · exact unique v V
    · rintro rfl
      have E := edge_window_flip (tiny_geometry R).2.2.2.2
      exact ((tiny_next_dynamic W Hh heads E).mpr (.inr R)).1

theorem tiny_exact_cycle {h : Nat} {C : History} (W : Shape h C) :
    ∀ n≤2*h-7, ∀ p u : P, pointWindow 0 2 n p →
      (freshHead (core h) (normalRoom h C) n p u ↔ tinyHead n p u) := by
  intro n
  induction n with
  | zero =>
    intro _ p u _
    refine ⟨fun F=>(Nat.lt_irrefl 0 F.2.1).elim,?_⟩
    simp [tinyHead]
  | succ n ih =>
    intro H p u w
    exact tiny_next_head W H (ih (by omega)) (p:=p) (u:=u) w

theorem terminal_leading_quiet {h : Nat} {C : History} (W : Shape h C)
    (large : 4≤h) (even : h%2=0) (p u : P) (halfroom : p.1<p.2)
    (leading : ((2*h-7:Nat):Int)≤p.1) :
    ¬freshHead everywhere C (2*h-7) p u := by
  intro F
  have half : (2*h-7)/2=h-4 := by omega
  have odd : (2*h-7)%2=1 := by omega
  have phase : (2*h-7)%4=1 := by omega
  have parity := (Wider70MovingLine.live_clock_phase W (by omega) p u F).2
  simp only [half,Wider70MovingLine.depth] at parity
  have gap : p.1+2≤p.2 := by omega
  have Wn : pointWindow 0 2 (2*h-7) (down h p) := by
    simp only [pointWindow,dx,ds,ridge,psum,down,half,odd]
    omega
  have proj := (Wider70FoldedExact.exact_fresh_projected W (by omega) p u halfroom).mp F
  have hot := (fresh_translate h (Wider70FoldedExact.projected C)
    (2*h-7) (down h p) (down h u)).mpr (by simpa only [up_down] using proj)
  have stamp := (tiny_exact_cycle W (2*h-7) (by omega) _ _ Wn).mp hot
  simp [tinyHead,phase] at stamp

theorem dyadic_terminal_leading_quiet {k : Nat} (K : 2≤k) {C : History}
    (W : Shape (2^k) C) (p u : P) (halfroom : p.1<p.2)
    (leading : ((2*(2^k)-7:Nat):Int)≤p.1) :
    ¬freshHead everywhere C (2*(2^k)-7) p u := by
  have h : 4≤(2:Nat)^k := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) K
  have E : (2:Nat)^k%2=0 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; omega
  exact terminal_leading_quiet W h E p u halfroom leading

end Wider70TinyLeadingCycle

namespace Wider70QuietTail
open NarrowRoomSimulation NarrowRoomWall

theorem new_head_after_empty_requires_nozzle {h n : Nat} {C : History} (W : Shape h C)
    (T : n<2*h) (quiet : empty C n) {p u : P}
    (F : freshHead everywhere C (n+1) p u) : jets h n u p := by
  have notOld : ¬meets C n p := by simpa only [Nat.add_sub_cancel] using F.2.2.1
  have e := (F.2.2.2 u).mpr rfl
  rcases (W.step n T p u).mp e with old|(forward|backward)
  · exact (notOld ⟨u,old⟩).elim
  · rcases forward.1.1 with ⟨v,live,_⟩|nozzle
    · exact (quiet p v live).elim
    · exact (notOld (jet_source_old W T nozzle)).elim
  · rcases backward.1.1 with ⟨v,live,_⟩|nozzle
    · exact (quiet u v live).elim
    · exact nozzle

theorem quiet_odd_step {h n : Nat} {C : History} (W : Shape h C)
    (T : n<2*h) (odd : n%2=1) (quiet : empty C n) : empty C (n+1) := by
  intro p u F
  rcases new_head_after_empty_requires_nozzle W T quiet F with
    ⟨m,_,_,eq,_,_⟩|⟨m,_,_,eq,_,_⟩ <;> omega

theorem pre_final_nozzle_packet {h : Nat} {C : History} (W : Shape h C)
    (H : 4≤h) (quiet : empty C (2*h-6)) {p u : P}
    (F : freshHead everywhere C (2*h-5) p u) :
      let b : Int := 2*h
      (p=(b-5,b-4) ∧ u=(b-6,b-3)) ∨ (p=(b-4,b-5) ∧ u=(b-3,b-6)) := by
  have t : 2*h-6+1=2*h-5 := by omega
  rw [←t] at F
  rcases new_head_after_empty_requires_nozzle W (by omega) quiet F with
    ⟨m,_,_,eq,U,P⟩|⟨m,_,_,eq,U,P⟩
  · rw [U,P]
    left
    refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega
  · have px := congrArg Prod.snd P
    have py := congrArg Prod.fst P
    have ux := congrArg Prod.snd U
    have uy := congrArg Prod.fst U
    simp only [NarrowRoomWall.swap] at px py ux uy
    right
    refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩ <;> dsimp only <;> omega

theorem quiet_from_last_six {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
    empty C (2*h-6) → empty C (2*h) := by
  intro quiet
  apply nominal_last_five W (by omega) (shape_mirror W)
  exact fun _ _ F => pre_final_nozzle_packet W H quiet F

theorem quiet_from_last_seven {h : Nat} {C : History} (W : Shape h C) (H : 4≤h) :
    empty C (2*h-7) → empty C (2*h) := by
  intro quiet
  apply quiet_from_last_six W H
  have t : 2*h-7+1=2*h-6 := by omega
  rw [←t]
  exact quiet_odd_step W (by omega) (by omega) quiet

end Wider70QuietTail

namespace Wider70EarlySeven
open NarrowRoomSimulation NarrowRoomWall Wider70FoldedExact Wider70QuietTail

theorem exact_end_from_far {k : Nat} (K : 2≤k) {C : History} (W : Shape (2^k) C)
    (far : ∀ p u : P, p.1<p.2 → p.1<((2*(2^k)-7:Nat):Int) →
      ¬freshHead everywhere C (2*(2^k)-7) p u) :
    empty C (2*(2^k)) := by
  have large : 4≤(2:Nat)^k := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) K
  apply Wider70QuietTail.quiet_from_last_seven W large
  apply (exact_half_exhaustion_iff W (by omega)).mp
  intro p u H
  have actual := (exact_fresh_projected W (by omega) p u H.1).mpr H
  by_cases out : p.1<((2*(2^k)-7:Nat):Int)
  · exact far p u H.1 out actual
  · exact Wider70TinyLeadingCycle.dyadic_terminal_leading_quiet K W p u H.1 (by omega) actual

#print axioms Wider70QuietTail.quiet_from_last_seven
#print axioms exact_end_from_far
end Wider70EarlySeven
