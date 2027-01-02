import Init.Omega

/-! Exact universal forcing identity behind the A335898 wide right strip.
The lower and upper quotient gates are stated as hypotheses here, not
inferred from observations of the sequence. -/
namespace A335898WideRight

def forcing (f : Nat → Nat) (w Q v j : Nat) : Bool :=
  decide (f (Q+1+j/v) = w+1)

def cool (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => g 0
  | i+2 => g (i+1) && !cool g i && !cool g (i+1)

theorem cool_disjoint (g : Nat → Bool) (i : Nat) :
    (cool g i).toNat + (cool g (i+1)).toNat ≤ 1 := by
  cases i with
  | zero => simpa [cool] using Bool.toNat_le (g 0)
  | succ j =>
    change (cool g (j+1)).toNat +
      (g (j+1) && !cool g j && !cool g (j+1)).toNat ≤ 1
    cases hg : g (j+1) <;> cases h0 : cool g j <;>
      cases h1 : cool g (j+1) <;> simp [hg,h0,h1]

theorem cool_separated (g : Nat → Bool) (i : Nat) (h : cool g i = true) :
    cool g (i+1) = false ∧ cool g (i+2) = false := by
  have hd := cool_disjoint g i
  constructor
  · cases hn : cool g (i+1) <;> simp_all
  · change (g (i+1) && !(cool g i) && !(cool g (i+1))) = false
    simp [h]

def child (f : Nat → Nat) (R t : Nat) : Nat :=
  f ((R+t-1)/f (R+t-1))

/-- The entire strip, not only a contiguous constant-drive collar, has
the exact two-step cooling word. Its width is the previous front plus one. -/
theorem right_wide_step
    (f : Nat → Nat)
    (frec : ∀ i, f (i+2)=f ((i+1)/f (i+1))+f (i/f i))
    {v w D P Q R : Nat}
    (hv : 2 ≤ v) (hvw : v=2*w) (hq : Q=w*(P+1))
    (hr : R=v*(Q+1)) (hd : 2*D+2≤Q)
    (old : ∀ i, D<i → i≤Q → f i=w)
    (oldStrip : ∀ t, 1≤t → t≤P+1 → f (Q+t)=w ∨ f (Q+t)=w+1)
    (before : f (R-1)=v) (start : f R=v) :
    ∀ u, u≤Q+1 → f (R+u)=v+(cool (forcing f w Q v) (u-1)).toNat+
      (cool (forcing f w Q v) u).toNat := by
  have rpos : 0<R := by
    rw [hr]
    exact Nat.mul_pos (by omega) (by omega)
  let g := forcing f w Q v
  have hvp : 0<v := by omega
  have mul0 : Q*v+v=R := by
    rw [hr,Nat.mul_add,Nat.mul_one,Nat.mul_comm v Q]
  have idx0 : (R-1)/v=Q := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]
      omega
  have recShift (i : Nat) : f (R+(i+1))=child f R (i+1)+child f R i := by
    have e1 : R+(i+1)-1=R+i-1+1 := by omega
    have e2 : R+(i+1)=R+i-1+2 := by omega
    unfold child
    rw [e1,e2]
    exact frec _
  have fromLow (i : Nat) (hi : i<Q+1) (e : f (R+i)=v) :
      f ((R+i)/f (R+i))=w+(g i).toNat := by
    have up : Q < (P+1)*v := by
      rw [hq,Nat.mul_comm (P+1) v]
      exact Nat.mul_lt_mul_of_pos_right (show w<v by omega) (by omega)
    have jdiv : i/v < P+1 := (Nat.div_lt_iff_lt_mul hvp).2 (by omega)
    have ht : 1+i/v≤P+1 := by simpa [Nat.add_comm] using (Nat.succ_le_of_lt jdiv)
    have value := oldStrip (1+i/v) (Nat.le_add_right _ _) ht
    rw [e,hr,Nat.add_comm (v*(Q+1)),Nat.add_mul_div_left _ _ hvp]
    have ind : i/v+(Q+1)=Q+(1+i/v) := by omega
    rw [ind]
    rcases value with val | val
    · have h : f (Q+1+i/v)=w := by simpa [Nat.add_assoc] using val
      simp [val,g,forcing,h]
    · have h : f (Q+1+i/v)=w+1 := by simpa [Nat.add_assoc] using val
      simp [val,g,forcing,h]
  have fromHigh (i : Nat) (hi : i<Q+1) (e : f (R+i)=v+1) :
      f ((R+i)/f (R+i))=w := by
    have low : (D+1)*(v+1) ≤ R := calc
      _ ≤ (D+1)*(2*v) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*(D+1))*v := by
        rw [← Nat.mul_assoc,Nat.mul_comm (D+1) 2]
      _ ≤ (Q+1)*v := Nat.mul_le_mul_right _ (by omega)
      _ = R := by rw [hr,Nat.mul_comm v (Q+1)]
    have l : D+1≤(R+i)/(v+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have u : (R+i)/(v+1)<Q+1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Q+1) v,←hr]
      omega)
    rw [e]
    exact old _ (by omega) (by omega)
  have onTag (i : Nat) (hi : i<Q+1) (x y : Bool)
      (sep : x.toNat+y.toNat≤1) (e : f (R+i)=v+x.toNat+y.toNat) :
      f ((R+i)/f (R+i))=w+(g i && !x && !y).toNat := by
    cases x <;> cases y
    · simpa using fromLow i hi (by simpa using e)
    · simpa using fromHigh i hi (by simpa using e)
    · simpa using fromHigh i hi (by simpa using e)
    · simp at sep
  have tags : ∀ t, t≤Q+1 → child f R t=w+(cool g t).toNat := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      cases t with
      | zero =>
        simpa [child,before,idx0,cool] using old Q (by omega) (Nat.le_refl Q)
      | succ t =>
        cases t with
        | zero =>
          simpa [child,cool,show R+1-1=R by omega] using fromLow 0 (by omega) (by simpa using start)
        | succ i =>
          have e : f (R+(i+1))=v+(cool g i).toNat+(cool g (i+1)).toNat := by
            rw [recShift i,ih (i+1) (by omega) (by omega),ih i (by omega) (by omega)]
            omega
          have z := onTag (i+1) (by omega) (cool g i) (cool g (i+1)) (cool_disjoint g i) e
          simpa only [child,cool,show R+(i+2)-1=R+(i+1) by omega] using z
  intro u hu
  cases u with
  | zero => simpa [cool] using start
  | succ i =>
    change f (R+(i+1))=v+(cool g (i+1-1)).toNat+(cool g (i+1)).toNat
    rw [recShift i,tags (i+1) hu,tags i (by omega),Nat.add_sub_cancel]
    omega

#print axioms cool_disjoint
#print axioms cool_separated
#print axioms right_wide_step

end A335898WideRight
