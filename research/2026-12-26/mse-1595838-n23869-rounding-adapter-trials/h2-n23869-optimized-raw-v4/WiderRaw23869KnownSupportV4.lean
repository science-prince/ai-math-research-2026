import WiderRaw23869IdentitiesV4
import WiderRaw23869PrimesSmallV4
import WiderRaw23869PrimesLargeV4
namespace WiderRaw23869KnownSupportV4
open WiderRaw23869SharedV4 WiderRaw23869IdentitiesV4 WiderGlobalUnsignedRankGateV1 WiderRaw23869PrimesSmallV4 WiderRaw23869PrimesLargeV4 WiderRankFastCutoff
theorem lowerPowerFacts {v : ℕ×ℕ} (hv : v∈knownPowers) :
    v.1.Prime ∧ 0<v.2 := by
  simp only [knownPowers,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨p5,by decide⟩
  · exact ⟨p11,by decide⟩
  · exact ⟨p13,by decide⟩
  · exact ⟨p29,by decide⟩
  · exact ⟨p71,by decide⟩
  · exact ⟨p89,by decide⟩
  · exact ⟨p199,by decide⟩
  · exact ⟨p311,by decide⟩
  · exact ⟨p331,by decide⟩
  · exact ⟨p433,by decide⟩
  · exact ⟨p557,by decide⟩
  · exact ⟨p661,by decide⟩
  · exact ⟨p911,by decide⟩
  · exact ⟨p2417,by decide⟩
  · exact ⟨p2729,by decide⟩
  · exact ⟨p3851,by decide⟩
  · exact ⟨p8681,by decide⟩
  · exact ⟨p12959,by decide⟩
  · exact ⟨p18229,by decide⟩
  · exact ⟨p21701,by decide⟩
  · exact ⟨p39161,by decide⟩
  · exact ⟨p44269,by decide⟩
  · exact ⟨p47741,by decide⟩
  · exact ⟨p67271,by decide⟩
  · exact ⟨p109121,by decide⟩
  · exact ⟨p141961,by decide⟩
  · exact ⟨p229769,by decide⟩
  · exact ⟨p347821,by decide⟩
  · exact ⟨p1288981,by decide⟩
  · exact ⟨p20910121,by decide⟩

theorem knownLowerFacts {p : ℕ} (h : p∈knownLower) :
    p.Prime ∧ p∣Nat.fib 23870 := by
  obtain ⟨a,ha,he⟩ := List.mem_map.mp h
  have hh := lowerPowerFacts ha
  subst p
  refine ⟨hh.1,?_⟩
  rw [splitIdentity]
  have hm : a.1^a.2∈(knownPowers.map (fun z => z.1^z.2)) :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  exact (dvd_pow_self _ (ne_of_gt hh.2)).trans
    ((dvdListProduct hm).trans (Nat.dvd_mul_left _ _))

theorem knownUpperFacts {p : ℕ} (h : p∈knownUpper) :
    p.Prime ∧ p∣Nat.fib 23869 := by
  have he : p=47737 := List.mem_singleton.mp h
  subst p
  refine ⟨p47737,?_⟩
  rw [← fastFib_eq (by decide : 23869<2^15)]
  decide +kernel

#print axioms lowerPowerFacts
#print axioms knownLowerFacts
#print axioms knownUpperFacts
end WiderRaw23869KnownSupportV4
