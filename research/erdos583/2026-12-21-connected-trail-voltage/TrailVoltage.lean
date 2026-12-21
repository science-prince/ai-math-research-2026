import Std

namespace TrailVoltage

def wrap (m x p : Nat) : Nat := if x+p<m then x+p else x+p-m

theorem wrap_lt {m x p : Nat} (hx : x<m) (hp : p<m) :
    wrap m x p<m := by unfold wrap; split <;> omega

theorem wrap_inj {m x p q : Nat} (_hx : x<m) (hp : p<m) (hq : q<m)
    (h : wrap m x p=wrap m x q) : p=q := by
  unfold wrap at h
  split at h <;> split at h <;> omega

theorem antipodal_tracks_disjoint {t x p q : Nat}
    (hx : x<2*t) (hp : p<t) (hq : q<t) :
    wrap (2*t) x p ≠ wrap (2*t) (wrap (2*t) x t) q := by
  unfold wrap
  split <;> split <;> split <;> omega

theorem translate_inj {m x y p : Nat} (hx : x<m) (hy : y<m) (_hp : p<m)
    (h : wrap m x p=wrap m y p) : x=y := by
  unfold wrap at h
  split at h <;> split at h <;> omega

theorem greedy_budget {l e : Nat} (hl : 1≤l) (he : 1≤e) :
    (l-1)+2*(e-1)<l+2*e := by omega

theorem signed_gap {m a b : Int} (ha : -m<a) (ha' : a<m)
    (hb : -m<b) (hb' : b<m) (h : a=b+2*m ∨ a=b-2*m) :
    False := by omega

#print axioms wrap_lt
#print axioms wrap_inj
#print axioms antipodal_tracks_disjoint
#print axioms translate_inj
#print axioms greedy_budget
#print axioms signed_gap

end TrailVoltage
