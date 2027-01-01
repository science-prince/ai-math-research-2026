import TailPacket00
import TailPacket01
import TailPacket02
import TailPacket03
import TailPacket04
import TailPacket05
import TailPacket06
import TailPacket07
import TailPacket08
import TailPacket09
import TailPacket10
import TailPacket11
import TailPacket12
import TailPacket13
import TailPacket14
import TailPacket15

namespace CubicGlobalTails
open CubicCompactTail

def keys (ps : List TailPacket) : List (Nat×Nat) :=
  ps.map (fun t => (t.e,t.q))

def Proved (D : Nat) (ks : List (Nat×Nat)) : Prop :=
  ∀ p q m : Nat, (m%D,q)∈ks → p^3+q≠q^m+p

theorem checked_list_keys (D : Nat) (marks : Array CheckedMark) (ps : List TailPacket)
    (ok : verifiedPacketList D marks ps=true) : Proved D (keys ps) := by
  intro p q m hit
  obtain ⟨t,hmt,ht⟩ := List.mem_map.mp hit
  have hp : t.e=m%D := congrArg Prod.fst ht
  have hq : t.q=q := congrArg Prod.snd ht
  have r := packetList_sound D p m marks ps t hmt hp.symm ok
  exact hq ▸ r

structure KeyPacket (D : Nat) where
  keys : List (Nat×Nat)
  proved : Proved D keys

def keyPacket0 : KeyPacket 2520 :=
  ⟨keys packets0, checked_list_keys 2520 allMarks packets0 packets0_ok⟩
theorem countPacket0 : keyPacket0.keys.length=64 := by decide +kernel
def keyPacket1 : KeyPacket 2520 :=
  ⟨keys packets1, checked_list_keys 2520 allMarks packets1 packets1_ok⟩
theorem countPacket1 : keyPacket1.keys.length=64 := by decide +kernel
def keyPacket2 : KeyPacket 2520 :=
  ⟨keys packets2, checked_list_keys 2520 allMarks packets2 packets2_ok⟩
theorem countPacket2 : keyPacket2.keys.length=64 := by decide +kernel
def keyPacket3 : KeyPacket 2520 :=
  ⟨keys packets3, checked_list_keys 2520 allMarks packets3 packets3_ok⟩
theorem countPacket3 : keyPacket3.keys.length=64 := by decide +kernel
def keyPacket4 : KeyPacket 2520 :=
  ⟨keys packets4, checked_list_keys 2520 allMarks packets4 packets4_ok⟩
theorem countPacket4 : keyPacket4.keys.length=64 := by decide +kernel
def keyPacket5 : KeyPacket 2520 :=
  ⟨keys packets5, checked_list_keys 2520 allMarks packets5 packets5_ok⟩
theorem countPacket5 : keyPacket5.keys.length=64 := by decide +kernel
def keyPacket6 : KeyPacket 2520 :=
  ⟨keys packets6, checked_list_keys 2520 allMarks packets6 packets6_ok⟩
theorem countPacket6 : keyPacket6.keys.length=64 := by decide +kernel
def keyPacket7 : KeyPacket 2520 :=
  ⟨keys packets7, checked_list_keys 2520 allMarks packets7 packets7_ok⟩
theorem countPacket7 : keyPacket7.keys.length=64 := by decide +kernel
def keyPacket8 : KeyPacket 2520 :=
  ⟨keys packets8, checked_list_keys 2520 allMarks packets8 packets8_ok⟩
theorem countPacket8 : keyPacket8.keys.length=64 := by decide +kernel
def keyPacket9 : KeyPacket 2520 :=
  ⟨keys packets9, checked_list_keys 2520 allMarks packets9 packets9_ok⟩
theorem countPacket9 : keyPacket9.keys.length=64 := by decide +kernel
def keyPacket10 : KeyPacket 2520 :=
  ⟨keys packets10, checked_list_keys 2520 allMarks packets10 packets10_ok⟩
theorem countPacket10 : keyPacket10.keys.length=64 := by decide +kernel
def keyPacket11 : KeyPacket 2520 :=
  ⟨keys packets11, checked_list_keys 2520 allMarks packets11 packets11_ok⟩
theorem countPacket11 : keyPacket11.keys.length=64 := by decide +kernel
def keyPacket12 : KeyPacket 2520 :=
  ⟨keys packets12, checked_list_keys 2520 allMarks packets12 packets12_ok⟩
theorem countPacket12 : keyPacket12.keys.length=64 := by decide +kernel
def keyPacket13 : KeyPacket 2520 :=
  ⟨keys packets13, checked_list_keys 2520 allMarks packets13 packets13_ok⟩
theorem countPacket13 : keyPacket13.keys.length=64 := by decide +kernel
def keyPacket14 : KeyPacket 2520 :=
  ⟨keys packets14, checked_list_keys 2520 allMarks packets14 packets14_ok⟩
theorem countPacket14 : keyPacket14.keys.length=64 := by decide +kernel
def keyPacket15 : KeyPacket 2520 :=
  ⟨keys packets15, checked_list_keys 2520 allMarks packets15 packets15_ok⟩
theorem countPacket15 : keyPacket15.keys.length=64 := by decide +kernel

def checkedKeys : List (KeyPacket 2520) := [keyPacket0,keyPacket1,keyPacket2,keyPacket3,keyPacket4,keyPacket5,keyPacket6,keyPacket7,keyPacket8,keyPacket9,keyPacket10,keyPacket11,keyPacket12,keyPacket13,keyPacket14,keyPacket15]

def tailKeys : List (Nat×Nat) := checkedKeys.flatMap KeyPacket.keys

theorem verified_key_count : tailKeys.length=1024 := by
  simp only [tailKeys,checkedKeys,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_nil,countPacket0,countPacket1,countPacket2,countPacket3,countPacket4,countPacket5,countPacket6,countPacket7,countPacket8,countPacket9,countPacket10,countPacket11,countPacket12,countPacket13,countPacket14,countPacket15]

theorem all_listed_pairs_excluded (p q m : Nat)
    (hit : (m%2520,q)∈tailKeys) : p^3+q≠q^m+p := by
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hit
  exact w.proved p q m hw

#print axioms checked_list_keys
#print axioms verified_key_count
#print axioms all_listed_pairs_excluded
end CubicGlobalTails

