import Std
set_option autoImplicit false
namespace SharedPorts
universe u
variable {V : Type u}

theorem arm_separate (T X : V → Prop) (a b : List V)
    (haT : ∀ x ∈ a, T x) (haX : ∀ x ∈ a, ¬ X x)
    (hb : ∀ x ∈ b, ¬ T x ∨ X x) :
    ∀ x ∈ a, ∀ y ∈ b, x ≠ y := by
  intro x hx y hy hxy
  subst y
  rcases hb x hy with hn | hx'
  · exact hn (haT x hx)
  · exact haX x hx hx'

theorem cap_arm_no_interface (mark : V) (H X : V → Prop)
    (rows : List V) (arm : List V)
    (hm : mark ∈ rows) (hH : H mark) (hne : mark ∉ arm)
    (hX : ∀ x, X x → H x)
    (hs : ∀ x ∈ arm, x ∈ rows)
    (hone : ∀ x ∈ rows, ∀ y ∈ rows, H x → H y → x = y) :
    ∀ x ∈ arm, ¬ X x := by
  intro x hx hxx
  have eq := hone x (hs x hx) mark hm (hX x hxx) hH
  exact hne (eq ▸ hx)

theorem pair_glue_simple (T X : V → Prop) (a b c : List V)
   (ha : a.Nodup) (hb : b.Nodup) (hc : c.Nodup)
   (haT : ∀ x ∈ a, T x) (haX : ∀ x ∈ a, ¬ X x)
   (hcT : ∀ x ∈ c, T x) (hcX : ∀ x ∈ c, ¬ X x)
   (hbV : ∀ x ∈ b, ¬ T x ∨ X x)
   (hac : ∀ x ∈ a, ∀ y ∈ c, x ≠ y) :
   (a ++ b ++ c).Nodup := by
  have hab := arm_separate T X a b haT haX hbV
  have hcb := arm_separate T X c b hcT hcX hbV
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨ha,hb,hab⟩, hc, ?_⟩
  intro x hx y hy
  rcases List.mem_append.mp hx with hxa | hxb
  · exact hac x hxa y hy
  · exact (hcb y hy x hxb).symm

theorem doubled_lift_overlap {N o m h r q b p : Nat}
    (hN : o + m = N) (sub : r ≤ h)
    (hEq : 2*p+h+q = 2*b+m)
    (hBound : 2*b ≤ o+r+q+1) : 2*p ≤ N+1 := by omega

theorem absorb_disconnected {N o m h r q b p bad heavy saving : Nat}
    (hn : N % 2 = 0) (hN : o+m=N)
    (hEq : 2*p+h+q=2*b+m)
    (hBound : 2*b+saving ≤ o+r+q+bad+heavy)
    (hBudget : r+bad+heavy ≤ h+saving+1) :
    p ≤ N/2 := by omega

theorem shared_size_parity {N w h q M : Nat}
    (hN : N % 2 = 0) (hpar : (w-h-q) % 2 = 0)
    (hsub : h+q ≤ w) (hM : M+w=N+q) :
    M % 2 = h % 2 := by omega

theorem near_full_leafless {N w h q M : Nat}
    (hM : M+1=N) (hSize : M+w=N+q) (hq : q=0)
    (hpar : (w-h-q) % 2=0) (hs : h+q ≤ w) :
    w=1 ∧ h=1 := by omega

theorem at_most_one_heavy {N d e rest : Nat}
    (h1 : N ≤ 2*(d-1)) (h2 : N ≤ 2*(e-1))
    (hN : 0 < N) (hSum : d+e+rest ≤ N) : False := by omega

#print axioms arm_separate
#print axioms cap_arm_no_interface
#print axioms pair_glue_simple
#print axioms doubled_lift_overlap
#print axioms absorb_disconnected
#print axioms shared_size_parity
#print axioms near_full_leafless
#print axioms at_most_one_heavy
end SharedPorts
