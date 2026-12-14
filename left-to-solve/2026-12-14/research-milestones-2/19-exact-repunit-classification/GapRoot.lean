import Root
open F22 R19
namespace Project19
set_option maxHeartbeats 1000000

theorem bound {u v h q i j : Nat} (hh : 0<h) (hq : 0<q) (hi : 0<i) (hj : 0<j)
    (eq : (1+h*q*i)*(1+h*q*j)+u*q=1+v*q^2) :
    (1+(v-1)%(h*h))*(h*q+1) ≤ v+h*u+h*h := by
  have hu : h*(i+j)+u+q*(h*h*(i*j))=q*v := by
    apply Nat.mul_left_cancel hq
    grind
  have lo : 0<h*(i+j)+u := Nat.lt_of_lt_of_le (Nat.mul_pos hh (by omega)) (Nat.le_add_right _ _)
  have hv := (Nat.mul_lt_mul_left hq).mp (show q*(h*h*(i*j)) < q*v by omega)
  let l := v - h*h*(i*j)
  have lp : 0<l := by unfold l; omega
  have vl : v=l+h*h*(i*j) := by unfold l;omega
  have el : h*(i+j)+u=l*q := by
    rw [vl,Nat.mul_add q, Nat.mul_comm q l] at hu
    omega
  have c : 1+(v-1)%(h*h) ≤ l := by
    rw [show v-1=l-1+h*h*(i*j) by omega,Nat.add_mul_mod_self_left]
    have := Nat.mod_le (l-1) (h*h)
    omega
  have le : i+j≤i*j+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [Nat.succ_mul,Nat.mul_succ];omega
  have hh' := Nat.mul_le_mul_left (h*h) le
  refine Nat.le_trans (Nat.mul_le_mul_right _ c) ?_
  have e : l*(h*q+1)=h*h*(i+j)+h*u+l := by
    have f := congrArg (fun z => h*z) el
    grind
  rw [e,Nat.add_assoc v]
  rw [Nat.mul_add _ (i*j) 1,Nat.mul_one] at hh'
  omega

theorem rootCriterion (N h q u v a : Nat) (hN : 1<N) (hh : 0<h) (hq : Pr q)
    (cop : h.Coprime q) (const : Forces N h)
    (eq : N+u*q=1+v*q^2)
    (large : v+h*u+h*h < (1+(v-1)%(h*h))*(h*q+1))
    (root : a^q%N=1) (ne : a%N≠1) : Pr N := by
  have qp := hq.1
  have dv : q ∣ N-1 := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_left q u)).mp
    rw [show N-1+u*q=v*q^2 by omega, Nat.pow_two]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  obtain ⟨p,hp,pd,pq⟩ := orderFactor hN hq dv root ne
  obtain ⟨z,ez⟩ := pd
  by_cases one : z=1
  · rwa [ez,one,Nat.mul_one]
  have zz : 1<z := by
    by_cases bad : z=0
    · rw [bad,Nat.mul_zero] at ez;omega
    · omega
  have qz : q ∣ z-1 := by
    have t : ∃ k, p=1+q*k := by
      obtain ⟨k,e⟩ := pq
      have := hp.1
      exact ⟨k,by omega⟩
    obtain ⟨k,ek⟩ := t
    apply (Nat.dvd_add_left (Nat.dvd_mul_right q (k*z))).mp
    rw [show z-1+q*(k*z)=N-1 by rw [ez,ek,Nat.add_mul, Nat.one_mul, Nat.mul_assoc];omega]
    exact dv
  have pd' : p ∣ N := ⟨z,ez⟩
  have zd : z ∣ N := ⟨p,ez.trans (Nat.mul_comm _ _)⟩
  obtain ⟨i,ei⟩ := cop.mul_dvd_of_dvd_of_dvd (const p hp pd') pq
  obtain ⟨j,ej⟩ := cop.mul_dvd_of_dvd_of_dvd (factors const (by omega) zd) qz
  have pp := hp.1
  have hi : 0<i := by
    by_cases e : i=0
    · rw [e,Nat.mul_zero] at ei;omega
    · omega
  have hj : 0<j := by
    by_cases e : j=0
    · rw [e,Nat.mul_zero] at ej;omega
    · omega
  have hx := bound (u:=u) (v:=v) hh (by omega : 0<q) hi hj
    (by rw [show 1+h*q*i=p by omega, show 1+h*q*j=z by omega,← ez];exact eq)
  omega
#print axioms bound
#print axioms rootCriterion
end Project19
