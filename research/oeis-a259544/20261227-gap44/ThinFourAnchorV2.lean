import ThinRetainedV4

namespace A259544ThinFourAnchorV1
open ThinMeanCoreV1 (code12 retained retainedB retainedB_spec code12_eq_iff)
open PackedOuterEightV1 (Good parts subparts mem_subparts subparts_nodup parts_eq disjoint_single clear clear_yes)

def keys (r u : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (k,s)::xs =>
    bif retainedB (u+s) (r+k) then code12 (u+s) (r+k) :: keys r u xs else keys r u xs

def paint (r u : Nat) : List (Nat × Nat) → Nat → Nat
  | [], m => m
  | (k,s)::xs, m =>
    bif retainedB (u+s) (r+k) then
      let j := code12 (u+s) (r+k)
      let bit := 1 <<< j
      bif (m &&& bit) == 0 then paint r u xs (m ||| bit) else 0
    else paint r u xs m

def block (p : List (Nat × Nat)) (r u : Nat) : Nat := paint r u p 0

private theorem markBit (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem paint_exact (r u : Nat) (p : List (Nat × Nat)) (m : Nat)
    (nd : (keys r u p).Nodup)
    (fresh : ∀ j ∈ keys r u p, m.testBit j = false) (i : Nat) :
    (paint r u p m).testBit i = (m.testBit i || decide (i ∈ keys r u p)) := by
  induction p generalizing m with
  | nil => simp [paint, keys]
  | cons x p ih =>
    obtain ⟨k,s⟩ := x
    cases hz : retainedB (u+s) (r+k)
    · have R : keys r u ((k,s)::p) = keys r u p := by
        simp only [keys,hz,cond_false]
      rw [R] at nd fresh ⊢
      rw [show paint r u ((k,s)::p) m = paint r u p m by simp only [paint,hz,cond_false]]
      exact ih m nd fresh
    · let j := code12 (u+s) (r+k)
      have R : keys r u ((k,s)::p) = j :: keys r u p := by simp only [keys,hz,cond_true,j]
      rw [R] at nd fresh ⊢
      have a := List.nodup_cons.mp nd
      have hm : m.testBit j = false := fresh j (by simp)
      have dis := disjoint_single hm
      have P : paint r u ((k,s)::p) m = paint r u p (m ||| (1 <<< j)) := by
        rw [paint,hz,cond_true]
        change (bif (m &&& (1 <<< j)) == 0 then paint r u p (m ||| (1 <<< j)) else 0) = _
        simp [dis]
      have new : ∀ x ∈ keys r u p, (m ||| (1 <<< j)).testBit x = false := by
        intro x hx
        have xj : j ≠ x := by
          intro e
          exact a.1 (e.symm ▸ hx)
        rw [Nat.testBit_or, markBit, fresh x (by simp [hx])]
        simp [xj]
      rw [P, ih _ a.2 new, Nat.testBit_or, markBit]
      by_cases e : i = j
      · subst i
        simp
      · simp [e,Ne.symm e]

theorem block_exact (r u : Nat) (p : List (Nat × Nat))
    (nd : (keys r u p).Nodup) (i : Nat) :
    (block p r u).testBit i = decide (i ∈ keys r u p) := by
  unfold block
  rw [paint_exact r u p 0 nd (by simp), Nat.zero_testBit, Bool.false_or]

theorem block_ne_zero (r u : Nat) (p : List (Nat × Nat))
    (nd : (keys r u p).Nodup) (i : Nat) (hi : i ∈ keys r u p) :
    block p r u ≠ 0 := by
  intro z
  have h := block_exact r u p nd i
  rw [z, Nat.zero_testBit, decide_eq_true hi] at h
  contradiction


private theorem keys_map (ss : List (List Nat)) (r u : Nat) :
    keys r u (ss.map fun s => (s.length,s.sum)) =
      (ss.filter fun s => retainedB (u+s.sum) (r+s.length)).map
        (fun s => code12 (u+s.sum) (r+s.length)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hz : retainedB (u+s.sum) (r+s.length)
    · have hb : ¬ (retainedB (u+s.sum) (r+s.length) : Bool) := by rw [hz]; decide
      have F : (s::ss).filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) =
          ss.filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) := by
        rw [List.filter_cons]
        exact if_neg hb
      rw [List.map_cons,keys,hz,cond_false,F,ih]
    · have F : (s::ss).filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) =
          s :: ss.filter (fun t : List Nat => retainedB (u+t.sum) (r+t.length)) := by
        rw [List.filter_cons]
        exact if_pos hz
      rw [List.map_cons,keys,hz,cond_true,F,List.map_cons,ih]

theorem keys_subparts (a : List Nat) (r u : Nat) :
    keys r u (parts a) =
      ((subparts a).filter fun s => retainedB (u+s.sum) (r+s.length)).map
        (fun s => code12 (u+s.sum) (r+s.length)) := by
  rw [parts_eq,keys_map]

theorem keys_nodup_of_good {a t e : List Nat} (ha : a.Nodup)
    (good : Good (a++t)) (he : e.Sublist t) :
    (keys e.length e.sum (parts a)).Nodup := by
  rw [keys_subparts]
  apply List.pairwise_map.mpr
  have H : ((subparts a).filter fun s => retainedB (e.sum+s.sum) (e.length+s.length)).Nodup :=
    List.Nodup.sublist List.filter_sublist (subparts_nodup ha)
  apply List.Pairwise.imp_of_mem (p := H)
  intro x y hx hy n same
  have hx' := List.mem_filter.mp hx
  have hy' := List.mem_filter.mp hy
  have sx := ((mem_subparts _ _).mp hx'.1).append he
  have sy := ((mem_subparts _ _).mp hy'.1).append he
  have rx : retained (x++e).sum (x++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using
      (retainedB_spec _ _).mp hx'.2
  have ry : retained (y++e).sum (y++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using
      (retainedB_spec _ _).mp hy'.2
  have ke : code12 (x++e).sum (x++e).length = code12 (y++e).sum (y++e).length := by
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using same
  have same' := (code12_eq_iff rx ry).mp ke
  exact n (List.append_inj_left' (good _ _ sx sy rx.1 ry.1 same') rfl)

theorem block_marks {a t e : List Nat}
    (ha : a.Nodup) (good : Good (a++t)) (he : e.Sublist t) (i : Nat) :
    (block (parts a) e.length e.sum).testBit i = true ↔
      ∃ s : List Nat, s.Sublist a ∧ retained (s++e).sum (s++e).length ∧
        code12 (s++e).sum (s++e).length = i := by
  rw [block_exact _ _ _ (keys_nodup_of_good ha good he),decide_eq_true_eq,
    keys_subparts,List.mem_map]
  constructor
  · rintro ⟨s,hs,eq⟩
    have hm := List.mem_filter.mp hs
    have r := (retainedB_spec _ _).mp hm.2
    refine ⟨s,(mem_subparts _ _).mp hm.1,?_,?_⟩
    · simpa only [List.sum_append,List.length_append,Nat.add_comm] using r
    · simpa only [List.sum_append,List.length_append,Nat.add_comm] using eq
  · rintro ⟨s,hs,r,eq⟩
    have r' : retained (e.sum+s.sum) (e.length+s.length) := by
      simpa only [List.sum_append,List.length_append,Nat.add_comm] using r
    refine ⟨s,List.mem_filter.mpr ⟨(mem_subparts _ _).mpr hs,(retainedB_spec _ _).mpr r'⟩,?_⟩
    simpa only [List.sum_append,List.length_append,Nat.add_comm] using eq

private theorem recover_extra {a t s e : List Nat}
    (hd : (a++t).Nodup) (hs : s.Sublist a) (he : e.Sublist t) :
    (s++e).filter (fun i => decide (i∈t)) = e := by
  have h := List.nodup_append.mp hd
  have ea : s.filter (fun i => decide (i∈t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have n : x ∉ t := fun hy => h.2.2 x (hs.subset hx) x hy rfl
    simp [n]
  have ee : e.filter (fun i => decide (i∈t)) = e :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (he.subset hx))
  rw [List.filter_append,ea,ee,List.nil_append]


theorem blocks_disjoint {a t e f : List Nat}
    (hd : (a++t).Nodup) (good : Good (a++t))
    (he : e.Sublist t) (hf : f.Sublist t) (n : e ≠ f) :
    (block (parts a) e.length e.sum &&& block (parts a) f.length f.sum) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  cases A : (block (parts a) e.length e.sum).testBit i <;>
    cases B : (block (parts a) f.length f.sum).testBit i
  all_goals first | rfl | skip
  have nd := (List.nodup_append.mp hd).1
  obtain ⟨s,hs,ls,es⟩ := (block_marks nd good he i).mp A
  obtain ⟨t',ht,lt,et⟩ := (block_marks nd good hf i).mp B
  have rel := (code12_eq_iff ls lt).mp (es.trans et.symm)
  have eq := good _ _ (hs.append he) (ht.append hf) ls.1 lt.1 rel
  have ce := congrArg (fun ys : List Nat => ys.filter (fun j => decide (j∈t))) eq
  rw [recover_extra hd hs he,recover_extra hd ht hf] at ce
  exact (n ce).elim

theorem block_nonzero_of_good {a t e : List Nat} {x : Nat}
    (ha : a.Nodup) (good : Good (a++t)) (he : e.Sublist t) (hx : [x].Sublist a)
    (h4 : e.length≤4) : block (parts a) e.length e.sum ≠ 0 := by
  let i := code12 ([x]++e).sum ([x]++e).length
  have K : 0 < ([x]++e).length ∧ ([x]++e).length≤5 := by simp; omega
  have p : retained ([x]++e).sum ([x]++e).length :=
    ⟨K.1,by have h:=K.2; omega,Or.inl (by have h:=K.2; omega)⟩
  have h := (block_marks ha good he i).mpr ⟨[x],hx,p,rfl⟩
  intro z
  rw [z,Nat.zero_testBit] at h
  contradiction

def cached (p : List (Nat × Nat)) (r u : Nat) : Nat :=
  bif r == 1 then (PackedOuterEightV1.Memo.make 7 (block p 1)).get u else
  bif r == 2 then (PackedOuterEightV1.Memo.make 8 (block p 2)).get u else
  bif r == 3 then (PackedOuterEightV1.Memo.make 9 (block p 3)).get u else block p r u

theorem cached_eq {p : List (Nat × Nat)} {r u : Nat}
    (hr : 0 < r) (h4 : r ≤ 4) (hu : u ≤ r*126) : cached p r u = block p r u := by
  have casesR : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases casesR with rfl | rfl | rfl | rfl
  · exact PackedOuterEightV1.Memo.get_make 7 u (by change u < 128; omega) (block p 1)
  · exact PackedOuterEightV1.Memo.get_make 8 u (by change u < 256; omega) (block p 2)
  · exact PackedOuterEightV1.Memo.get_make 9 u (by change u < 512; omega) (block p 3)
  · rfl

private theorem sum_bound (l : List Nat) (W : Nat) (h : ∀ x ∈ l, x ≤ W) :
    l.sum ≤ l.length * W := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ha := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def selected (R : List Nat) : List (List Nat) :=
  (subparts R).filter (fun e => e.length != 0)

def attach (p : List (Nat × Nat)) (v : Nat) (R : List Nat) : Bool :=
  clear ((selected R).map (fun e => cached p e.length e.sum)) v

theorem attach_of_good {a t R : List Nat} {x : Nat}
    (hd : (a++t).Nodup) (good : Good (a++t))
    (hx : [x].Sublist a) (hR : R.Sublist t) (hR4 : R.length ≤ 4)
    (hT : ∀ x ∈ t, x ≤ 126) :
    attach (parts a) (block (parts a) 0 0) R = true := by
  have hnd := List.nodup_append.mp hd
  have desc : ∀ e ∈ selected R, e.Sublist t ∧ 0 < e.length ∧ e.length ≤ 4 ∧ e.sum ≤ e.length*126 := by
    intro e j
    have hm := List.mem_filter.mp j
    have eo := (mem_subparts _ _).mp hm.1
    have et := eo.trans hR
    have ep := bne_iff_ne.mp hm.2
    exact ⟨et,by omega,Nat.le_trans eo.length_le hR4,sum_bound _ _ (fun x hx => hT x (et.subset hx))⟩
  have mg : (selected R).map (fun e => cached (parts a) e.length e.sum) =
      (selected R).map (fun e => block (parts a) e.length e.sum) :=
    List.map_inj_left.mpr (fun e he =>
      cached_eq (desc e he).2.1 (desc e he).2.2.1 (desc e he).2.2.2)
  unfold attach
  rw [mg]
  apply clear_yes
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact block_nonzero_of_good hnd.1 good (desc e he).1 hx (desc e he).2.2.1
  · apply List.pairwise_map.mpr
    have nd : (selected R).Nodup :=
      List.Nodup.sublist List.filter_sublist (subparts_nodup (List.Nodup.sublist hR hnd.2.1))
    exact List.Pairwise.imp_of_mem
      (fun hu hv ne => blocks_disjoint hd good (desc _ hv).1 (desc _ hu).1 (Ne.symm ne)) nd
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    have ne : e ≠ [] := fun h => by
      have k := (desc e he).2.1
      rw [h] at k
      simp at k
    exact blocks_disjoint hd good (desc e he).1 (List.nil_sublist _) ne


private theorem orderedRange (p n : Nat) : (List.range' p n).Pairwise (· < ·) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_,ih _⟩
    intro a h
    obtain ⟨i,_,e⟩ := List.mem_range'.mp h
    omega

def rowCertified (w h b : Nat) : Bool :=
  let z := w-h
  let p := parts [0,b,z,w]
  let v := block p 0 0
  let E (c d : Nat) := attach p v [c,d]
  let T (c d x : Nat) := attach p v [c,d,x]
  let Bad (c d x y : Nat) := !(E x y) || !(T c x y) || !(T d x y) || !(attach p v [c,d,x,y])
  bif v == 0 then true else
    OuterQuadSkeletonV1.graph E T Bad
      ((List.range' (b+1) (z-b-1)).filter (fun x => attach p v [x]))

set_option maxHeartbeats 3000000 in
theorem row_sound {w b c d x y z : Nat}
    (hs : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hw : w ≤ 126)
    (g : Good ([0,b,z,w]++[c,d,x,y]))
    (hr : rowCertified w (w-z) b = true) : False := by
  let a := [0,b,z,w]
  let t := [c,d,x,y]
  let p := parts a
  let v := block p 0 0
  let E (c d : Nat) := attach p v [c,d]
  let T (c d x : Nat) := attach p v [c,d,x]
  let Bad (c d x y : Nat) := !(E x y) || !(T c x y) || !(T d x y) || !(attach p v [c,d,x,y])
  let V := (List.range' (b+1) (z-b-1)).filter (fun x => attach p v [x])
  have hd : (a++t).Nodup := by simp [a,t]; omega
  have h0 : [0].Sublist a := List.Sublist.cons_cons _ (List.nil_sublist _)
  have hT : ∀ j ∈ t, j ≤ 126 := by
    intro j h
    simp only [t,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have base : v ≠ 0 :=
    block_nonzero_of_good (List.nodup_append.mp hd).1 g (List.nil_sublist t) h0 (by simp)
  have single (j : Nat) (hj : [j].Sublist t) (hlo : b < j) (hhi : j < z) : j ∈ V :=
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨j-(b+1),by omega,by omega⟩,
      attach_of_good hd g h0 hj (by change 1 ≤ 4; decide) hT⟩
  have sc : [c].Sublist t := List.Sublist.cons_cons _ (List.nil_sublist _)
  have sd : [d].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  have sx : [x].Sublist t := List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have sy : [y].Sublist t := List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scd : [c,d].Sublist t := List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _))
  have scx : [c,x].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have scy : [c,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sdx : [d,x].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have sdy : [d,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sxy : [x,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scdx : [c,d,x].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.nil_sublist _)))
  have scdy : [c,d,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have scxy : [c,x,y].Sublist t := List.Sublist.cons_cons _ (List.Sublist.cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have sdxy : [d,x,y].Sublist t := List.Sublist.cons _ (List.Sublist.cons_cons _
    (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have pcd : E c d = true := attach_of_good hd g h0 scd (by change 2 ≤ 4; decide) hT
  have pcx : E c x = true := attach_of_good hd g h0 scx (by change 2 ≤ 4; decide) hT
  have pcy : E c y = true := attach_of_good hd g h0 scy (by change 2 ≤ 4; decide) hT
  have pdx : E d x = true := attach_of_good hd g h0 sdx (by change 2 ≤ 4; decide) hT
  have pdy : E d y = true := attach_of_good hd g h0 sdy (by change 2 ≤ 4; decide) hT
  have pxy : E x y = true := attach_of_good hd g h0 sxy (by change 2 ≤ 4; decide) hT
  have qcdx : T c d x = true := attach_of_good hd g h0 scdx (by change 3 ≤ 4; decide) hT
  have qcdy : T c d y = true := attach_of_good hd g h0 scdy (by change 3 ≤ 4; decide) hT
  have qcxy : T c x y = true := attach_of_good hd g h0 scxy (by change 3 ≤ 4; decide) hT
  have qdxy : T d x y = true := attach_of_good hd g h0 sdxy (by change 3 ≤ 4; decide) hT
  have ALL : attach p v [c,d,x,y] = true :=
    attach_of_good hd g h0 (List.Sublist.refl _) (by change 4 ≤ 4; decide) hT
  have BAD : Bad c d x y = false := by simp [Bad,pxy,qcxy,qdxy,ALL]
  have graph : OuterQuadSkeletonV1.graph E T Bad V = true := by
    rw [rowCertified, show w - (w-z) = z by omega] at hr
    change (bif v == 0 then true else OuterQuadSkeletonV1.graph E T Bad V) = true at hr
    have hbeq : (v == 0) = false := by
      cases e : (v == 0)
      · rfl
      · exact (base (beq_iff_eq.mp e)).elim
    rwa [hbeq,cond_false] at hr
  exact OuterQuadSkeletonV1.graph_no_four ((orderedRange _ _).filter _)
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    (single c sc (by omega) (by omega)) (single d sd (by omega) (by omega))
    (single x sx (by omega) (by omega)) (single y sy (by omega) (by omega))
    pcd pcx pcy pdx pdy qcdx qcdy graph BAD


end A259544ThinFourAnchorV1

#print axioms A259544ThinFourAnchorV1.paint_exact
#print axioms A259544ThinFourAnchorV1.block_marks
#print axioms A259544ThinFourAnchorV1.blocks_disjoint
#print axioms A259544ThinFourAnchorV1.block_nonzero_of_good
#print axioms A259544ThinFourAnchorV1.cached_eq
#print axioms A259544ThinFourAnchorV1.attach_of_good
#print axioms A259544ThinFourAnchorV1.row_sound
