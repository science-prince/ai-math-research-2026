import V788Dispatch
import V788Physical

namespace A023393UnifiedArcDispatch
open Set A023393FinalLiteralCertificates A023393ClippedCorner A023393LiteralRealGateBridge
open scoped BigOperators
noncomputable section

abbrev Raw := A023393RawArcInstantiation.RawArc
abbrev Log := A023393LiteralSquareLog.Arc
abbrev Acute := A023393LiteralAcute.Arc
abbrev Zero := A023393LiteralAcute.ZeroArc

def radius (m : Nat→ℝ) (i : Nat) : ℝ := m i/1000
def mixed (m : Nat→ℝ) (i : Nat) : ℝ := if i<2 then (m i)^2 else m i

def InCell (n : Nat) (m : Nat→ℝ) : Prop :=
  A023393LiteralCover.InBox (A023393LiteralCover.bases n) (fun i=>m i.val) ∧
  ∀ i, 7 ≤ i →m i=5013

theorem cellBounds {n : Nat} {m : Nat→ℝ} (M : InCell n m) (i : Nat) :
    m i∈Icc (radiiLo n i : ℝ) (radiiHi n i : ℝ) := by
  by_cases h : i<7
  · simpa only [radiiLo,radiiHi,dif_pos h,Set.mem_Icc] using M.1 ⟨i,h⟩
  · simp [radiiLo,radiiHi,h,M.2 i (by omega)]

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

theorem descriptor_parts {n k : Nat} {D : Int} {e : LiteralStep} {d : Descriptor}
    (H : descriptorOK n k D e d=true) :
    proper d ∧ radiiMatch n k d ∧ rowMatch D d e ∧ kindsMatch k d ∧
    (∀ i:Fin 7,entry e.row i.val=coordCoeff d i.val) ∧
    (7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0) := by
  have r := Bool.and_eq_true_iff.mp H
  have u := Bool.and_eq_true_iff.mp r.2
  obtain ⟨A,B,C,K⟩ : proper d ∧ radiiMatch n k d ∧ rowMatch D d e ∧ kindsMatch k d :=
    of_decide_eq_true r.1
  have E (i : Fin 7) : entry e.row i.val=coordCoeff d i.val :=
    of_decide_eq_true (List.all_eq_true.mp u.1 i.val (List.mem_range.mpr i.isLt))
  obtain ⟨U,V⟩ : (7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0) := of_decide_eq_true u.2
  exact ⟨A,B,C,K,E,U,V⟩

def lineValue (m : Nat→ℝ) (d : Descriptor) : ℝ :=
  (Real.pi/((d.den:ℝ)*1000000))*((d.u:ℝ)*mixed m d.src+(d.v:ℝ)*mixed m d.dst+(d.w:ℝ))

private theorem indicatorSum (m : Nat→ℝ) (i : Nat) (p : Int) (h : 7 ≤ i →p=0) :
    (∑ j : Fin 7, (if j.val=i then (p:ℝ) else 0)*mixed m j.val)=(p:ℝ)*mixed m i := by
  by_cases Hi : i<7
  · let ki : Fin 7 := ⟨i,Hi⟩
    calc
      _ = ∑ j : Fin 7, (if j=ki then (p:ℝ)*mixed m ki.val else 0) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases H : j=ki
        · subst j
          simp [ki]
        · have Hn : j.val≠i := fun e=>H (Fin.ext e)
          simp [H,Hn]
      _ = _ := by simp [ki]
  · simp [h (by omega)]

theorem eval_two (m : Nat→ℝ) (d : Descriptor) (e : LiteralStep)
    (H : ∀ i:Fin 7,entry e.row i.val=coordCoeff d i.val)
    (U : 7≤d.src→d.u=0) (V : 7≤d.dst→d.v=0) :
    eval e.row (fun i=>mixed m i.val)=(d.u:ℝ)*mixed m d.src+(d.v:ℝ)*mixed m d.dst := by
  calc
    _ = ∑ j : Fin 7, ((if j.val=d.src then (d.u:ℝ) else 0) * mixed m j.val +
        (if j.val=d.dst then (d.v:ℝ) else 0)*mixed m j.val) := by
      unfold eval
      apply Finset.sum_congr rfl; intro j _
      rw [H,coordCoeff]
      by_cases a : j.val=d.src <;> by_cases b : j.val=d.dst <;> simp [a,b,add_mul]
    _ = _ := by rw [Finset.sum_add_distrib,indicatorSum m d.src d.u U,indicatorSum m d.dst d.v V]

theorem line_matches {n k : Nat} {D : Int} {e : LiteralStep} {d : Descriptor}
    (H : descriptorOK n k D e d=true) (m : Nat→ℝ) :
    (Real.pi/((D:ℝ)*1000000))*(eval e.row (fun i=>mixed m i.val)+(e.constant:ℝ))=lineValue m d := by
  obtain ⟨_,_,R,_,C,U,V⟩ := descriptor_parts H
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

private theorem raw_sound {n : Nat} {m : Nat→ℝ} {a : Raw} (M : InCell n m)
    (T : a∈A023393RawArcInstantiation.table) (B : radiiMatch n 0 (rawDesc a))
    (K : kindsMatch 0 (rawDesc a)) :
    lineValue m (rawDesc a)≤angular (radius m (rawDesc a).src) (radius m (rawDesc a).dst) := by
  let d := rawDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : radius m d.src∈Icc ((a.x0:ℝ)/1000) ((a.x1:ℝ)/1000) :=
    rawEndpoint A0 A1 (cellBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.y0:ℝ)/1000) ((a.y1:ℝ)/1000) :=
    rawEndpoint B0 B1 (cellBounds M d.dst)
  have h0 : ¬d.src<2 := fun h=>K.1.mpr h rfl
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393RawArcInstantiation.each_raw_arc T concave_arccos01 hx hy
  change _ ≤ angular (radius m d.src) (radius m d.dst) at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=m d.src from by unfold mixed; rw [if_neg h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393RawArcInstantiation.α,A023393RawArcInstantiation.κ,oneTick,radius]
  dsimp [d,rawDesc]
  ring

private theorem log_sound {n : Nat} {m : Nat→ℝ} {a : Log} (M : InCell n m)
    (R : ∀ i,0<m i) (T : a∈A023393LiteralSquareLog.table) (B : radiiMatch n 1 (logDesc a))
    (K : kindsMatch 1 (logDesc a)) :
    lineValue m (logDesc a)≤angular (radius m (logDesc a).src) (radius m (logDesc a).dst) := by
  let d := logDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc (((a.x0:ℝ)/1000)^2) (((a.x1:ℝ)/1000)^2) :=
    sqNatEndpoint A0 A1 (R d.src).le (cellBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.y0:ℝ)/1000) ((a.y1:ℝ)/1000) :=
    rawEndpoint B0 B1 (cellBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393LiteralSquareLog.exact_square_log_arc T hx hy
  rw [Real.sqrt_sq (rad_pos R d.src).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393LiteralSquareLog.pcoef,A023393LiteralSquareLog.ycoef,A023393LiteralSquareLog.constant,oneTick,radius]
  dsimp [d,logDesc]
  ring

private theorem acute_sound {n : Nat} {m : Nat→ℝ} {a : Acute} (M : InCell n m)
    (R : ∀ i,0<m i) (A : 4≤(radius m 0)^2+(radius m 1)^2)
    (T : a∈A023393LiteralAcute.table) (P : proper (acuteDesc a))
    (B : radiiMatch n 2 (acuteDesc a))
    (K : kindsMatch 2 (acuteDesc a)) :
    lineValue m (acuteDesc a)≤angular (radius m (acuteDesc a).src) (radius m (acuteDesc a).dst) := by
  let d := acuteDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc ((a.a:ℝ)/1000000) ((a.b:ℝ)/1000000) :=
    sqIntEndpoint A0 A1 (R d.src).le (cellBounds M d.src)
  have hy : (radius m d.dst)^2∈Icc ((a.c:ℝ)/1000000) ((a.d:ℝ)/1000000) :=
    sqIntEndpoint B0 B1 (R d.dst).le (cellBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : d.dst<2 := K.2.mp (by decide)
  have order : d.src<d.dst := P.1
  have e0 : d.src=0 := by omega
  have e1 : d.dst=1 := by omega
  have H : 4≤(radius m d.src)^2+(radius m d.dst)^2 := by simpa only [e0,e1] using A
  have G := A023393LiteralAcute.exact_acute_arc T hx hy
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

private theorem zero_sound {n : Nat} {m : Nat→ℝ} {a : Zero} (M : InCell n m)
    (R : ∀ i,0<m i) (T : a∈A023393LiteralAcute.zeroTable) (B : radiiMatch n 3 (zeroDesc a))
    (K : kindsMatch 3 (zeroDesc a)) :
    lineValue m (zeroDesc a)≤angular (radius m (zeroDesc a).src) (radius m (zeroDesc a).dst) := by
  let d := zeroDesc a
  obtain ⟨A0,A1,B0,B1⟩ := B
  have hx : (radius m d.src)^2∈Icc ((a.a:ℝ)/1000000) ((a.b:ℝ)/1000000) :=
    sqIntEndpoint A0 A1 (R d.src).le (cellBounds M d.src)
  have hy : radius m d.dst∈Icc ((a.c:ℝ)/1000) ((a.d:ℝ)/1000) :=
    rawIntEndpoint B0 B1 (cellBounds M d.dst)
  have h0 : d.src<2 := K.1.mp (by decide)
  have h1 : ¬d.dst<2 := by
    intro h
    have p := K.2.mpr h
    simp [yPow] at p
  have G := A023393LiteralAcute.exact_zero_arc T hx hy
  rw [Real.sqrt_sq (rad_pos R d.src).le] at G
  convert G using 1
  change lineValue m d=_
  unfold lineValue
  rw [show mixed m d.src=(m d.src)^2 from by unfold mixed; rw [if_pos h0],
    show mixed m d.dst=m d.dst from by unfold mixed; rw [if_neg h1]]
  simp only [A023393LiteralAcute.coef,A023393LiteralAcute.ycoef,A023393LiteralAcute.cen,oneTick,radius]
  dsimp [d,zeroDesc]
  ring

theorem linked_arccos_bound {n : Nat} {m : Nat→ℝ} {D : Int} {e : LiteralStep}
    {r : Ref} {d : Descriptor} (H : lookup r=some d)
    (C : descriptorOK n r.kind D e d=true) (M : InCell n m) (R : ∀ i,0<m i)
    (A : 4≤(radius m 0)^2+(radius m 1)^2) :
    lineValue m d≤angular (radius m d.src) (radius m d.dst) := by
  obtain ⟨P,B,_,K,_,_,_⟩ := descriptor_parts C
  match hr : r.kind with
  | 0 =>
    simp only [lookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact raw_sound M (atGroup_mem ha) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 1 =>
    simp only [lookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact log_sound M R (atGroup_mem ha) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 2 =>
    simp only [lookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact acute_sound M R A (atGroup_mem ha) P (by simpa only [hr] using B) (by simpa only [hr] using K)
  | 3 =>
    simp only [lookup,hr,Option.map_eq_some_iff] at H
    obtain ⟨a,ha,rfl⟩ := H
    exact zero_sound M R (List.mem_of_getElem? ha) (by simpa only [hr] using B) (by simpa only [hr] using K)
  | k+4 => simp [lookup,hr] at H

theorem all_literal_angles {n : Nat} (hn : n<55) {C : LiteralLeaf} (hc : table[n]?=some C)
    {m : Nat→ℝ} (M : InCell n m) (R : ∀ i,0<m i) (A : 4≤(radius m 0)^2+(radius m 1)^2)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    (Real.pi/((C.geometry.divisor:ℝ)*1000000))*
      (eval e.row (fun i=>mixed m i.val)+(e.constant:ℝ))
      ≤A023393RealCirculation.angle (radius m e.src) (radius m e.dst) := by
  obtain ⟨r,d,hd,hd'⟩ := every_directed_arc hn hc hw he
  have Q := linked_arccos_bound hd hd' M R A
  have orient := (descriptor_parts hd').2.2.1.1
  rw [line_matches hd' m]
  change _≤angular (radius m e.src) (radius m e.dst)
  rcases orient with ⟨Q0,Q1⟩ | ⟨Q0,Q1⟩
  · rw [Q0,Q1]
    exact Q
  · rw [Q0,Q1,angular_symm]
    exact Q

end
end A023393UnifiedArcDispatch
#print axioms A023393UnifiedArcDispatch.eval_two
#print axioms A023393UnifiedArcDispatch.line_matches
#print axioms A023393UnifiedArcDispatch.linked_arccos_bound
#print axioms A023393UnifiedArcDispatch.all_literal_angles
