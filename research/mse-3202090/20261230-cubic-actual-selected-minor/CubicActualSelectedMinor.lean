
namespace CubicActualSelectedMinor

open Lean.Grind Std CubicRankSelect CubicSyntheticRoots

def decodeRow {K L : Nat} (hL : 0<L) (i : Fin (K*L)) : Fin K×Fin L :=
  (⟨i.val/L,(Nat.div_lt_iff_lt_mul hL).mpr i.isLt⟩,⟨i.val%L,Nat.mod_lt _ hL⟩)

def encodeRow {K L : Nat} (p : Fin K×Fin L) : Fin (K*L) :=
  ⟨p.1.val*L+p.2.val,by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at h
    have h' := Nat.add_lt_add_left p.2.isLt (p.1.val*L)
    exact Nat.lt_of_lt_of_le h' h⟩

theorem encode_decode {K L : Nat} (hL : 0<L) (i : Fin (K*L)) :
    encodeRow (decodeRow hL i)=i := by
  apply Fin.ext
  change i.val/L*L+i.val%L=i.val
  rw [Nat.add_comm (i.val/L*L) (i.val%L),Nat.mul_comm (i.val/L) L]
  exact Nat.mod_add_div _ _

theorem decode_encode {K L : Nat} (hL : 0<L) (p : Fin K×Fin L) :
    decodeRow hL (encodeRow p)=p := by
  apply Prod.ext
  · apply Fin.ext
    change (p.1.val*L+p.2.val)/L=p.1.val
    rw [Nat.add_comm,Nat.mul_comm p.1.val L,Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt p.2.isLt,Nat.zero_add]
  · apply Fin.ext
    change (p.1.val*L+p.2.val)%L=p.2.val
    rw [Nat.add_comm,Nat.mul_comm p.1.val L,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]

theorem mem_rowsRaw {K L : Nat} (p : Fin K×Fin L) : p∈rowsRaw K L := by
  apply List.mem_flatMap.mpr
  exact ⟨p.2,List.mem_finRange p.2,List.mem_map.mpr ⟨p.1,List.mem_finRange p.1,rfl⟩⟩

theorem rowsRaw_nodup (K L : Nat) : (rowsRaw K L).Nodup := by
  have aux (xs : List (Fin L)) (h : xs.Nodup) :
      (xs.flatMap (fun j => (List.finRange K).map (fun i=>(i,j)))).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih nt,?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange K)).imp
          (fun hn eq=>hn (congrArg Prod.fst eq))
      · intro p hp q hq e
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
        obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hq
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
        have ae : a=b := congrArg Prod.snd e
        exact na (ae.symm ▸ hb)
  exact aux _ (List.nodup_finRange L)

theorem rowsRaw_perm_finRange (K L : Nat) (hL : 0<L) :
    (rowsRaw K L).Perm ((List.finRange (K*L)).map (decodeRow hL)) := by
  have nd : ((List.finRange (K*L)).map (decodeRow hL)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (K*L))).imp (fun a b=>a (by
      have c := congrArg encodeRow b
      simpa only [encode_decode] using c))
  apply (List.perm_ext_iff_of_nodup (rowsRaw_nodup K L) nd).mpr
  intro p
  refine ⟨fun _=>List.mem_map.mpr ⟨encodeRow p,List.mem_finRange _,decode_encode hL p⟩,
    fun _=>mem_rowsRaw p⟩

section Algebra

variable {F : Type} [Field F]
attribute [local instance] Semiring.natCast

theorem perm_sums_eq {I : Type} (f : I→F) {xs ys : List I} (p : xs.Perm ys) :
    (xs.map f).sum=(ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y zs =>
    simp only [List.map_cons,List.sum_cons]
    grind only
  | trans p q ihp ihq => exact ihp.trans ihq

theorem fsum_eq_list (n : Nat) (f : Fin n→F) :
    fsum n f=((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,ih]

def laurentEntry {K L R S : Nat} (hL : 0<L) (choose : Nat→Nat→Nat) (a1 a2 : F)
    (m : Nat) (i : Fin (K*L)) (j : Fin R×Fin S) : F :=
  (choose (j.1.val*m+j.2.val) (decodeRow hL i).1.val:F)*
    (a1^j.1.val*a2^j.2.val)^(decodeRow hL i).2.val

theorem raw_combo_eq {K L R S : Nat} (hL : 0<L) (choose : Nat→Nat→Nat) (a1 a2 : F)
    (m : Nat) (v : Fin (K*L)→F) (j : Fin R×Fin S) :
    ((rowsRaw K L).map (fun q =>
      v (encodeRow q)*(choose (j.1.val*m+j.2.val) q.1.val:F)*(a1^j.1.val*a2^j.2.val)^q.2.val)).sum=
      combo (laurentEntry hL choose a1 a2 m) v j := by
  rw [perm_sums_eq _ (rowsRaw_perm_finRange K L hL)]
  simp only [combo,fsum_eq_list,List.map_map,Function.comp_def,encode_decode,laurentEntry,
    Semiring.mul_assoc]

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Actual selected column map of the original binomial matrix, and
    nonzero value of the same intended signed determinant. The universal
    two null-vector rules still describe the determinant implementation. -/
theorem actual_laurent_minor {K L : Nat} (hL : 0<L) (choose : Nat→Nat→Nat)
    (choose0 : ∀ n,choose n 0=1) (chooseEmpty : ∀ k,choose 0 (k+1)=0)
    (chooseStep : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1))
    (a1 a2 u s : F) (m R S2 : Nat)
    (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠0) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤m) (hcard : (K-1)*L<R*S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) →
      numericDet A (choices d)=0) :
    ∃ c : Fin (K*L) → Fin R×Fin (S2+L-1), Function.Injective c ∧
      numericDet (fun i j=>laurentEntry hL choose a1 a2 m i (c j)) (choices (K*L))≠0 := by
  let A : Fin (K*L)→(Fin R×Fin (S2+L-1))→F := laurentEntry hL choose a1 a2 m
  have ind : RowsIndependent A := by
    intro v e i
    have z := CubicOrderedRankAdapter.full_rectangle_laurent_binomial_rows
      choose (fun k l=>v (encodeRow (k,l))) choose0 chooseEmpty chooseStep
      a1 a2 u s m R S2 choices hnat h1 hu hs ratio hms hcard hleft hker (by
        intro r hr w hw
        have eq := raw_combo_eq hL choose a1 a2 m v (⟨r,hr⟩,⟨w,hw⟩)
        rw [eq]
        exact e (⟨r,hr⟩,⟨w,hw⟩))
    have z' := z (decodeRow hL i).1 (decodeRow hL i).2
    simpa only [Prod.eta,encode_decode] using z'
  obtain ⟨c,cinj,hc⟩ := choose_square_columns (K*L) _ A ind
  refine ⟨c,cinj,?_⟩
  intro z
  obtain ⟨v,⟨j,hj⟩,r⟩ := hleft (K*L) (fun i j=>A i (c j)) z
  apply hj
  apply hc v _ j
  intro k
  simpa only [combo,fsum_eq_list] using r k

end Algebra

#print axioms encode_decode
#print axioms decode_encode
#print axioms mem_rowsRaw
#print axioms rowsRaw_nodup
#print axioms rowsRaw_perm_finRange
#print axioms perm_sums_eq
#print axioms fsum_eq_list
#print axioms raw_combo_eq
#print axioms actual_laurent_minor

end CubicActualSelectedMinor
