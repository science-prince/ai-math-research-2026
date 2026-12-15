import Sieve
open F22 R19
namespace Project19
set_option maxHeartbeats 1000000

theorem geometric {a : Nat} (ha : 0 < a) (n : Nat) :
    ∃ s, a^n = 1+(a-1)*s ∧ ∀ p, a%p=1 → s%p=n%p := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    refine ⟨1+a*s, ?_, ?_⟩
    · rw [Nat.pow_succ,hs]; have : a-1+1=a := by omega
      conv => rhs; arg 2; rw [Nat.mul_add,Nat.mul_one]
      grind
    · intro p hp
      rw [Nat.add_mod, Nat.mul_mod, hp, h _ hp, Nat.one_mul, ← Nat.add_mod, Nat.add_mod_mod, Nat.add_comm 1 n]

theorem orderFactor {a N q : Nat} (hN : 1<N) (hq : Pr q) (dn : q ∣ N-1)
    (root : a^q % N = 1) (nz : a % N ≠ 1) :
    ∃ p, Pr p ∧ p ∣ N ∧ q ∣ p-1 := by
  have pp := hq.1
  have ha : 0<a := by
    by_cases z : a=0
    · rw [z,Nat.zero_pow (by omega),Nat.zero_mod] at root; contradiction
    · omega
  obtain ⟨s,hs,he⟩ := geometric ha q
  have d : N ∣ (a-1)*s := by
    rw [hs] at root
    have := Nat.mod_add_div (1+(a-1)*s) N
    exact ⟨(1+(a-1)*s)/N, by omega⟩
  have nc : 1 < Nat.gcd N s := by
    have := Nat.gcd_pos_of_pos_left s (by omega : 0<N)
    by_cases cop : Nat.Coprime N s
    · obtain ⟨j,hj⟩ := cop.dvd_of_dvd_mul_right d
      exfalso; apply nz
      rw [show a=1+N*j by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hN]
    · rw [Nat.coprime_iff_gcd_eq_one] at cop;omega
  obtain ⟨p,hp1,hpG,fac⟩ := minDiv nc
  have hp := irr hp1 fac
  have pd := Nat.dvd_trans hpG (Nat.gcd_dvd_left N s)
  have sd := Nat.dvd_trans hpG (Nat.gcd_dvd_right N s)
  have ne : a % p ≠ 1 := by
    intro e
    have pq := Nat.dvd_of_mod_eq_zero ((he _ e).symm.trans (Nat.mod_eq_zero_of_dvd sd))
    have h0 := Nat.dvd_trans pq dn
    have : p ∣ 1 := (Nat.dvd_add_right h0).mp (by rwa [show N-1+1=N by omega])
    rw [Nat.dvd_one] at this;omega
  have root' : a^q % p=1 := by
    rw [← Nat.mod_mod_of_dvd _ pd,root,Nat.mod_eq_of_lt hp1]
  obtain ⟨m,hm,ord⟩ := order hp1 (by omega : 0<q) root'
  have neq : m≠1 := by
    intro e
    have eq := (ord 1).mpr (by simp [e])
    rw [Nat.pow_one] at eq
    exact ne eq
  have na : ¬ p ∣ a := by
    intro dv
    rw [Nat.pow_mod, Nat.mod_eq_zero_of_dvd dv, Nat.zero_pow (by omega), Nat.zero_mod] at root'
    contradiction
  have eq := primeDivisor hq ((ord q).mp root') (by omega)
  refine ⟨p,hp,pd,?_⟩
  rw [← eq]
  exact (ord _).mp (fermat hp na)

#print axioms orderFactor
end Project19
