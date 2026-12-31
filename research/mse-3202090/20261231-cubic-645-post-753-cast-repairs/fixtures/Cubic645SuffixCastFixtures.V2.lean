import Init

namespace Cubic645SuffixCastFixtures

theorem density_cast (K R S Strue : Nat) (Sgeo : S=Strue)
    (GG : (100000000:Int)*(R:Int)*(Strue:Int)<102858837*((K:Int)*6)) :
    (100000000:Int)*(R:Int)*(S:Int)<102858837*(((K*6:Nat):Int)) := by
  have sixI : ((6:Nat):Int)=(6:Int) := rfl
  simpa only [Int.natCast_mul,sixI,Sgeo] using GG

theorem sign_natSub_cast (p q J : Nat) (pp : 1≤p) (hJ : p-1=q*J) :
    (p:Int)-1=(q:Int)*(J:Int) := by
  have h := congrArg (fun v:Nat=>(v:Int)) hJ
  simpa only [Int.natCast_sub pp,Int.natCast_one,Int.natCast_mul] using h

theorem sign_natAdd_cast (p q J : Nat) (hJ : p+1=q*J) :
    (p:Int)-(-1)=(q:Int)*(J:Int) := by
  have h := congrArg (fun v:Nat=>(v:Int)) hJ
  simpa only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.sub_neg] using h

theorem odd_nat_int_cast (q : Nat) (o : ∃ d:Nat, q=2*d+1) : (q:Int)%2=1 := by
  obtain ⟨d,u⟩ := o
  omega

#print axioms density_cast
#print axioms sign_natSub_cast
#print axioms sign_natAdd_cast
#print axioms odd_nat_int_cast

end Cubic645SuffixCastFixtures
