import Gaps
namespace Gap7
def residue (p g h u k : Nat) : Bool :=
  ((k+g)^7+(k+u)^7)%p == (k^7+(k+u+h)^7)%p

theorem exactResidue (p g h u x : Nat)
    (he : (x+g)^7+(x+u)^7=x^7+(x+u+h)^7) :
    residue p g h u (x%p) = true := by
  have a (m : Nat) : (x%p+m)^7 % p=(x+m)^7 % p := by
    rw [Nat.pow_mod (x%p+m),Nat.pow_mod (x+m),Nat.mod_add_mod]
  have b : (x%p)^7%p=x^7%p := (Nat.pow_mod x 7 p).symm
  unfold residue
  apply beq_iff_eq.mpr
  rw [Nat.add_mod ((x%p+g)^7),Nat.add_mod ((x%p)^7)]
  rw [Nat.add_assoc (x%p) u h,a g,a u,b,a (u+h)]
  rw [← Nat.add_mod,← Nat.add_mod,← Nat.add_assoc x u h,he]

def moduli := [4,5,11,13,17,19,23]
def obstruction (g h u : Nat) :=
  moduli.any fun p => 0 < p && (List.range p).all fun k => !residue p g h u k

theorem cross : survivors.all (fun e => survivors.all (fun f =>
    !(e.1 ≤ f.1 && e.1-e.2 == f.1-f.2) || obstruction e.1 e.2 f.1)) = true := by
  decide +kernel

theorem diameter (c a b d : Nat) (hca : c<a) (hab : a≤b) (hbd : b<d)
    (eq : a^7+b^7=c^7+d^7) : 128 < b-c := by
  have z := nested c a b d hca hab hbd eq
  have l := z.1
  apply Nat.lt_of_not_ge
  intro h
  have s := z.2.2.2 (by omega)
  have t : (b-c,d-a) ∈ survivors := by
    apply necessary c a (b-c) (d-a) (by omega) (by omega) h
    rw [Nat.add_sub_of_le (by omega : c≤b),Nat.add_sub_of_le (by omega : a≤d),Nat.add_comm]
    exact eq
  have e := List.all_eq_true.mp
    (List.all_eq_true.mp cross _ s) _ t
  have e1 : a-c≤b-c := by omega
  have e2 : a-c-(d-b)=b-c-(d-a) := by omega
  have o : obstruction (a-c) (d-b) (b-c) = true := by simpa [e1,e2] using e
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp o
  have v : 0<p := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 (c%p)
    (List.mem_range.mpr (Nat.mod_lt _ v))
  have he : (c+(a-c))^7+(c+(b-c))^7=c^7+(c+(b-c)+(d-b))^7 := by
    rw [Nat.add_sub_of_le (by omega : c≤a),Nat.add_sub_of_le (by omega : c≤b),
        Nat.add_sub_of_le (by omega : b≤d)]
    exact eq
  rw [exactResidue _ _ _ _ _ he] at r
  contradiction

theorem diameterMultiple (r c a b d : Nat) (hr : 0<r)
    (hca : c<a) (hab : a≤b) (hbd : b<d)
    (eq : a^(r*7)+b^(r*7)=c^(r*7)+d^(r*7)) : 128 < b^r-c^r := by
  simp only [Nat.pow_mul] at eq
  exact diameter _ _ _ _ (Nat.pow_lt_pow_left hca (by omega))
    (Nat.pow_le_pow_left hab r) (Nat.pow_lt_pow_left hbd (by omega)) eq

#print axioms diameter
#print axioms diameterMultiple
end Gap7
