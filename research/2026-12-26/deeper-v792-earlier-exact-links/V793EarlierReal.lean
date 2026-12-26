import V792EarlierLinks

namespace A023393EarlierJoin
open Set A023393FinalLiteralCertificates A023393ClippedCorner A023393LiteralRealGateBridge A023393UnifiedArcDispatch
open scoped BigOperators
noncomputable section

abbrev Flat := A023393EarlierFlat.Arc
abbrev Raw := A023393RawArcInstantiation.RawArc
abbrev Log := A023393LiteralSquareLog.Arc
abbrev Acute := A023393LiteralAcute.Arc
abbrev Zero := A023393LiteralAcute.ZeroArc


def EarlyInBox (n : Nat) (m : Nat→ℝ) : Prop :=
  A023393LiteralCover.InBox (baseBox n) (fun i=>m i.val) ∧
  ∀ i, 7 ≤ i →m i=5013

theorem earlyBounds {n : Nat} {m : Nat→ℝ} (M : EarlyInBox n m) (i : Nat) :
    m i∈Icc (earlyLo n i : ℝ) (earlyHi n i : ℝ) := by
  by_cases h : i<7
  · simpa only [earlyLo,earlyHi,dif_pos h,Set.mem_Icc] using M.1 ⟨i,h⟩
  · simp [earlyLo,earlyHi,h,M.2 i (by omega)]

private theorem radiusBounds {m : Nat→ℝ} {i l u : Nat}
    (h : m i∈Icc (l:ℝ) (u:ℝ)) :
    radius m i∈Icc ((l:ℝ)/1000) ((u:ℝ)/1000) :=
  ⟨div_le_div_of_nonneg_right h.1 (by norm_num),div_le_div_of_nonneg_right h.2 (by norm_num)⟩

private theorem sqBounds {m : Nat→ℝ} {i l u : Nat}
    (hi : 0≤m i) (h : m i∈Icc (l:ℝ) (u:ℝ)) :
    (radius m i)^2∈Icc (((l:ℝ)/1000)^2) (((u:ℝ)/1000)^2) := by
  have R := radiusBounds h
  have z0 : 0≤radius m i := div_nonneg hi (by norm_num)
  exact ⟨(sq_le_sq₀ (by positivity) z0).2 R.1,(sq_le_sq₀ z0 (by positivity)).2 R.2⟩

theorem early_parts {n k : Nat} {D : Int} {e : LiteralStep} {d : Descriptor}
    (H : descOK n k D e d=true) :
    proper d ∧ earlyRadii n k d ∧ rowMatch D d e ∧ kindsMatch k d ∧
    (∀ i:Fin 7,entry e.row i.val=coordCoeff d i.val) ∧
    (7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0) := by
  have r := Bool.and_eq_true_iff.mp H
  have u := Bool.and_eq_true_iff.mp r.2
  obtain ⟨_,A,B,C,K⟩ : d.cell=n ∧ proper d ∧ earlyRadii n k d ∧ rowMatch D d e ∧ kindsMatch k d :=
    of_decide_eq_true r.1
  have E (i : Fin 7) : entry e.row i.val=coordCoeff d i.val :=
    of_decide_eq_true (List.all_eq_true.mp u.1 i.val (List.mem_range.mpr i.isLt))
  obtain ⟨U,V⟩ : (7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0) := of_decide_eq_true u.2
  exact ⟨A,B,C,K,E,U,V⟩


theorem early_line_matches {n k : Nat} {D : Int} {e : LiteralStep} {d : Descriptor}
    (H : descOK n k D e d=true) (m : Nat→ℝ) :
    (Real.pi/((D:ℝ)*1000000))*(eval e.row (fun i=>mixed m i.val)+(e.constant:ℝ))=lineValue m d := by
  obtain ⟨_,_,R,_,C,U,V⟩ := early_parts H
  rw [lineValue,eval_two m d e C U V,R.2.1,R.2.2]

private theorem rad_pos {m : Nat→ℝ} (H : ∀ i,0<m i) (i : Nat) : 0<radius m i :=
  div_pos (H i) (by norm_num)

private theorem rawEndpoint {a b l u : Nat} {m : Nat→ℝ} {i : Nat}
    (A : (a:Int)=l) (B : (b:Int)=u) (H : m i∈Icc (l:ℝ) (u:ℝ)) :
    radius m i∈Icc ((a:ℝ)/1000) ((b:ℝ)/1000) := by
  have Ea := Int.ofNat.inj A
  have Eb := Int.ofNat.inj B
  simpa only [Ea,Eb] using radiusBounds H

private theorem rawIntEndpoint {a b : Int} {l u : Nat} {m : Nat→ℝ} {i : Nat}
    (A : a=l) (B : b=u) (H : m i∈Icc (l:ℝ) (u:ℝ)) :
    radius m i∈Icc ((a:ℝ)/1000) ((b:ℝ)/1000) := by
  simpa only [A,B,Int.cast_natCast] using radiusBounds H

private theorem sqNatEndpoint {a b l u : Nat} {m : Nat→ℝ} {i : Nat}
    (A : (a:Int)=l) (B : (b:Int)=u) (hi : 0≤m i) (H : m i∈Icc (l:ℝ) (u:ℝ)) :
    (radius m i)^2∈Icc (((a:ℝ)/1000)^2) (((b:ℝ)/1000)^2) := by
  have Ea := Int.ofNat.inj A
  have Eb := Int.ofNat.inj B
  simpa only [Ea,Eb] using sqBounds hi H

private theorem sqIntEndpoint {a b : Int} {l u : Nat} {m : Nat→ℝ} {i : Nat}
    (A : a=(l:Int)^2) (B : b=(u:Int)^2) (hi : 0≤m i) (H : m i∈Icc (l:ℝ) (u:ℝ)) :
    (radius m i)^2∈Icc ((a:ℝ)/1000000) ((b:ℝ)/1000000) := by
  have Q (a : Nat) : (((a:Int)^2:Int):ℝ)/1000000=((a:ℝ)/1000)^2 := by
    push_cast
    ring
  simpa only [A,B,Q] using sqBounds hi H

private theorem raw_early_sound {n : Nat} {m : Nat→ℝ} {a : Raw} (M : EarlyInBox n m)
    (T : A023393RawArcInstantiation.rawOK a=true) (B : earlyRadii n 0 (rawDesc a))
    (K : kindsMatch 0 (rawDesc a)) :
    lineValue m (rawDesc a)≤angular (radius m (rawDesc a).src) (radius m (rawDesc a).dst) := by
  let d := rawDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : radius m d.src∈Icc ((a.x0:ℝ)/1000) ((a.x1:ℝ)/1000) :=
    rawEndpoint A0 A1 (earlyBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.y0:ℝ)/1000) ((a.y1:ℝ)/1000) :=
    rawEndpoint B0 B1 (earlyBounds M d.dst)
  have h0 : ¬d.src<2 := fun h=>K.1.mpr h rfl
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393RawArcInstantiation.raw_arc_real a T concave_arccos01 hx hy
  change _ ≤ angular (radius m d.src) (radius m d.dst) at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=m d.src from by unfold mixed; rw [if_neg h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393RawArcInstantiation.α,A023393RawArcInstantiation.κ,oneTick,radius]
  dsimp [d,rawDesc]
  ring

private theorem log_early_sound {n : Nat} {m : Nat→ℝ} {a : Log} (M : EarlyInBox n m)
    (R : ∀ i,0<m i) (T : A023393LiteralSquareLog.arcOK a=true) (B : earlyRadii n 1 (logDesc a))
    (K : kindsMatch 1 (logDesc a)) :
    lineValue m (logDesc a)≤angular (radius m (logDesc a).src) (radius m (logDesc a).dst) := by
  let d := logDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc (((a.x0:ℝ)/1000)^2) (((a.x1:ℝ)/1000)^2) :=
    sqNatEndpoint A0 A1 (R d.src).le (earlyBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.y0:ℝ)/1000) ((a.y1:ℝ)/1000) :=
    rawEndpoint B0 B1 (earlyBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393LiteralSquareLog.literal_low_real a T hx hy
  rw [Real.sqrt_sq (rad_pos R d.src).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393LiteralSquareLog.pcoef,A023393LiteralSquareLog.ycoef,A023393LiteralSquareLog.constant,oneTick,radius]
  dsimp [d,logDesc]
  ring

private theorem acute_early_sound {n : Nat} {m : Nat→ℝ} {a : Acute} (M : EarlyInBox n m)
    (R : ∀ i,0<m i) (A : 4≤(radius m 0)^2+(radius m 1)^2)
    (T : A023393LiteralAcute.good a=true) (P : proper (acuteDesc a))
    (B : earlyRadii n 2 (acuteDesc a))
    (K : kindsMatch 2 (acuteDesc a)) :
    lineValue m (acuteDesc a)≤angular (radius m (acuteDesc a).src) (radius m (acuteDesc a).dst) := by
  let d := acuteDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc ((a.a:ℝ)/1000000) ((a.b:ℝ)/1000000) :=
    sqIntEndpoint A0 A1 (R d.src).le (earlyBounds M d.src)
  have hy : (radius m d.dst)^2∈Icc ((a.c:ℝ)/1000000) ((a.d:ℝ)/1000000) :=
    sqIntEndpoint B0 B1 (R d.dst).le (earlyBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : d.dst<2 := K.2.mp (by decide)
  have order : d.src<d.dst := P.1
  have e0 : d.src=0 := by omega
  have e1 : d.dst=1 := by omega
  have H : 4≤(radius m d.src)^2+(radius m d.dst)^2 := by simpa only [e0,e1] using A
  have G := A023393LiteralAcute.acute_real a T hx hy
    (sq_pos_of_pos (rad_pos R d.src)) (sq_pos_of_pos (rad_pos R d.dst)) H
  rw [Real.sqrt_sq (rad_pos R d.src).le,Real.sqrt_sq (rad_pos R d.dst).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=(m d.dst)^2 from by unfold mixed; rw [if_pos h1]]
  simp only [A023393LiteralAcute.coef,A023393LiteralAcute.cen,oneTick,radius]
  dsimp [d,acuteDesc]
  ring

private theorem zero_early_sound {n : Nat} {m : Nat→ℝ} {a : Zero} (M : EarlyInBox n m)
    (R : ∀ i,0<m i) (T : A023393LiteralAcute.zeroOK a=true) (B : earlyRadii n 3 (zeroDesc a))
    (K : kindsMatch 3 (zeroDesc a)) :
    lineValue m (zeroDesc a)≤angular (radius m (zeroDesc a).src) (radius m (zeroDesc a).dst) := by
  let d := zeroDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc ((a.a:ℝ)/1000000) ((a.b:ℝ)/1000000) :=
    sqIntEndpoint A0 A1 (R d.src).le (earlyBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.c:ℝ)/1000) ((a.d:ℝ)/1000) :=
    rawIntEndpoint B0 B1 (earlyBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393LiteralAcute.zero_arc_real a T hx hy
  rw [Real.sqrt_sq (rad_pos R d.src).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393LiteralAcute.coef,A023393LiteralAcute.ycoef,A023393LiteralAcute.cen,oneTick,radius]
  dsimp [d,zeroDesc]
  ring

private theorem flat_early_sound {n : Nat} {m : Nat→ℝ} {a : Flat} (M : EarlyInBox n m)
    (R : ∀ i,0<m i) (Ord : Monotone m) (T : A023393EarlierFlat.flatOK a=true)
    (P : proper (flatDesc a)) (B : earlyRadii n 4 (flatDesc a))
    (K : kindsMatch 4 (flatDesc a)) :
    lineValue m (flatDesc a)≤angular (radius m (flatDesc a).src) (radius m (flatDesc a).dst) := by
  let d := flatDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc ((a.a:ℝ)/1000000) ((a.b:ℝ)/1000000) :=
    sqIntEndpoint A0 A1 (R d.src).le (earlyBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.c:ℝ)/1000) ((a.d:ℝ)/1000) :=
    rawIntEndpoint B0 B1 (earlyBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have X : radius m d.src≤radius m d.dst :=
    div_le_div_of_nonneg_right (Ord P.1.le) (by norm_num)
  have Y : Real.sqrt ((radius m d.src)^2)≤radius m d.dst := by
    simpa only [Real.sqrt_sq (rad_pos R d.src).le] using X
  have G := A023393EarlierFlat.sound_flat a T hx hy Y
  rw [Real.sqrt_sq (rad_pos R d.src).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393EarlierFlat.Acoef,A023393EarlierFlat.Bcoef,A023393EarlierFlat.Kcoef,oneTick,radius]
  dsimp [d,flatDesc]
  ring

theorem linked_early_arccos {n : Nat} {m : Nat→ℝ} {D : Int} {e : LiteralStep}
    {r : Ref} {d : Descriptor} (H : earlyLookup r=some d)
    (C : descOK n r.kind D e d=true) (M : EarlyInBox n m) (R : ∀ i,0<m i)
    (A : 4≤(radius m 0)^2+(radius m 1)^2) (Ord : Monotone m) :
    lineValue m d≤angular (radius m d.src) (radius m d.dst) := by
  obtain ⟨P,B,_,K,_,_,_⟩ := early_parts C
  match hr : r.kind with
  | 0 =>
    simp only [earlyLookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact raw_early_sound M (List.all_eq_true.mp A023393EarlierRaw.exact_earlier_arcs a (atGroup_mem ha)) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 1 =>
    simp only [earlyLookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact log_early_sound M R (List.all_eq_true.mp A023393EarlierLog.exact_earlier_arcs a (atGroup_mem ha)) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 2 =>
    simp only [earlyLookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact acute_early_sound M R A (List.all_eq_true.mp A023393EarlierAcute.exact_earlier_arcs a (atGroup_mem ha)) P (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 3 =>
    simp only [earlyLookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact zero_early_sound M R (List.all_eq_true.mp A023393EarlierZero.exact_earlier_arcs a (atGroup_mem ha)) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 4 =>
    simp only [earlyLookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact flat_early_sound M R Ord (List.all_eq_true.mp A023393EarlierFlat.exact_earlier_arcs a (atGroup_mem ha)) P
      (by simpa only [hr] using B) (by simpa only [hr] using K)
  | k+5 => simp [earlyLookup,hr] at H

theorem all_early_literal_angles {n : Nat} (hn : n<62) {C : LiteralLeaf} (hc : earlyLeaf n=some C)
    {m : Nat→ℝ} (M : EarlyInBox n m) (R : ∀ i,0<m i) (A : 4≤(radius m 0)^2+(radius m 1)^2) (Ord : Monotone m)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    (Real.pi/((C.geometry.divisor:ℝ)*1000000))*
      (eval e.row (fun i=>mixed m i.val)+(e.constant:ℝ))
      ≤A023393RealCirculation.angle (radius m e.src) (radius m e.dst) := by
  obtain ⟨r,d,hd,hd'⟩ := each_early_step hn hc hw he
  have Q := linked_early_arccos hd hd' M R A Ord
  have orient := (early_parts hd').2.2.1.1
  rw [early_line_matches hd' m]
  change _≤angular (radius m e.src) (radius m e.dst)
  rcases orient with ⟨Q0,Q1⟩ | ⟨Q0,Q1⟩
  · rw [Q0,Q1]
    exact Q
  · rw [Q0,Q1,angular_symm]
    exact Q

end
end A023393EarlierJoin
#print axioms A023393EarlierJoin.early_line_matches
#print axioms A023393EarlierJoin.linked_early_arccos
#print axioms A023393EarlierJoin.all_early_literal_angles
