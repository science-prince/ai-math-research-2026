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
set_option maxRecDepth 48000
set_option maxHeartbeats 15000000

theorem append_verified (D : Nat) (marks : Array CheckedMark) (a b : List TailPacket)
    (ha : verifiedPacketList D marks a=true) (hb : verifiedPacketList D marks b=true) :
    verifiedPacketList D marks (a++b)=true := by
  unfold verifiedPacketList at *
  simp only [List.all_append,ha,hb,Bool.and_self]

def allPackets : List TailPacket := packets0 ++ packets1 ++ packets2 ++ packets3 ++ packets4 ++ packets5 ++ packets6 ++ packets7 ++ packets8 ++ packets9 ++ packets10 ++ packets11 ++ packets12 ++ packets13 ++ packets14 ++ packets15
theorem allPackets_verified : verifiedPacketList 2520 allMarks allPackets=true := by
  unfold allPackets
  exact append_verified _ _ _ _ packets0_ok (append_verified _ _ _ _ packets1_ok (append_verified _ _ _ _ packets2_ok (append_verified _ _ _ _ packets3_ok (append_verified _ _ _ _ packets4_ok (append_verified _ _ _ _ packets5_ok (append_verified _ _ _ _ packets6_ok (append_verified _ _ _ _ packets7_ok (append_verified _ _ _ _ packets8_ok (append_verified _ _ _ _ packets9_ok (append_verified _ _ _ _ packets10_ok (append_verified _ _ _ _ packets11_ok (append_verified _ _ _ _ packets12_ok (append_verified _ _ _ _ packets13_ok (append_verified _ _ _ _ packets14_ok (packets15_ok)))))))))))))))


theorem all_packet_count : allPackets.length=1024 := by decide +kernel

def tailKeys : List (Nat×Nat) := allPackets.map (fun t => (t.e,t.q))

theorem all_listed_pairs_excluded (p q m : Nat)
    (hit : (m%2520,q)∈tailKeys) : p^3+q≠q^m+p := by
  obtain ⟨t,hmt,ht⟩ := List.mem_map.mp hit
  have hp : t.e=m%2520 := congrArg Prod.fst ht
  have hq : t.q=q := congrArg Prod.snd ht
  have R := packetList_sound 2520 p m allMarks allPackets t hmt hp.symm allPackets_verified
  exact hq ▸ R
#print axioms append_verified
#print axioms allPackets_verified
#print axioms all_packet_count
#print axioms all_listed_pairs_excluded
end CubicGlobalTails
