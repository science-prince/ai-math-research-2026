#!/usr/bin/env python3
from pathlib import Path
from collections import defaultdict
import hashlib,json,sys
here=Path(".")
c=json.loads(Path(sys.argv[1]).read_text())
assert c["D"]==2520 and not c["missing"] and len(c["covered"])==1024
r=c["covered"]
marks=defaultdict(set)
for a in r:
    q,e,g,ws=a["q"],a["e"],a["g"],a["ws"]
    assert q==25+24*a["j"] and len(ws)==g
    for b,(l,h) in enumerate(ws):
        assert h%g==0 and pow(q,2520*h,l)==1
        for u in range(h//g):
            marks[l].add((pow(q,e+2520*(b+g*u),l)-q)%l)
assert len(marks)==178 and sum(map(len,marks.values()))==1617
indices={l:i for i,l in enumerate(sorted(marks))}
buckets=[[] for _ in range(18)]
for l in sorted(marks,reverse=True):
    min(buckets,key=sum).append(l)
modids=[]; pktids=[]
def write(n,s): (here/(n+".lean")).write_text(s,encoding="utf-8")

for i,ls in enumerate(buckets):
    mod="TailMarks%02d"%i;modids.append(mod)
    lines=["import CompactTail","namespace CubicGlobalTails","open CubicForbiddenGroupBit CubicCompactTail",
           "set_option maxRecDepth 38000","set_option maxHeartbeats 35000000"]
    for l in sorted(ls):
        ys=sorted(marks[l]);s=json.dumps(ys,separators=(",",":"));w=hex(sum(1<<j for j in ys))
        fmt=".bits "+w if len(ys)>=3 or len(w)<len(s) else ".listed "+s
        lines+= [f"def m{l} : Marks := {fmt}",f"theorem ok{l} : readyCompact {l} m{l}=true := by decide +kernel",
                 f"def ready{l} : CheckedMark := ⟨{l},m{l},ok{l}⟩",f"#print axioms ok{l}"]
    write(mod,"\n".join(lines+["end CubicGlobalTails",""]))
write("TailMarksJoin","\n".join([f"import {x}" for x in modids]+
    ["namespace CubicGlobalTails","open CubicCompactTail","set_option maxRecDepth 38000",
     "def allMarks : Array CheckedMark := #["+ ",".join(f"ready{l}" for l in sorted(marks))+"]",
     "theorem mark_count : allMarks.size=178 := by decide +kernel",
     "#print axioms mark_count","end CubicGlobalTails",""]))

r.sort(key=lambda a:(a["j"],a["e"]))
for start in range(0,len(r),64):
    i=start//64;mod="TailPacket%02d"%i;pktids.append(mod)
    records=[]
    for a in r[start:start+64]:
        ws=",".join(f"⟨{indices[l]},{h}⟩" for l,h in a["ws"])
        records.append(f"⟨{a['q']},{a['e']},{a['g']},#[{ws}]⟩")
    k=f"packets{i}"
    text="\n".join(["import TailMarksJoin","namespace CubicGlobalTails","open CubicCompactTail",
                   "set_option maxRecDepth 48000","set_option maxHeartbeats 35000000",
                   f"def {k} : List TailPacket := ["+",\n".join(records)+"]",
                   f"theorem {k}_ok : verifiedPacketList 2520 allMarks {k}=true := by decide +kernel",
                   f"#print axioms {k}_ok","end CubicGlobalTails",""])
    write(mod,text)
suffix=r"""
namespace CubicGlobalTails
open CubicCompactTail
set_option maxRecDepth 48000
set_option maxHeartbeats 15000000

theorem append_verified (D : Nat) (marks : Array CheckedMark) (a b : List TailPacket)
    (ha : verifiedPacketList D marks a=true) (hb : verifiedPacketList D marks b=true) :
    verifiedPacketList D marks (a++b)=true := by
  unfold verifiedPacketList at *
  simp only [List.all_append,ha,hb,Bool.and_self]

def allPackets : List TailPacket := """
suffix+=" ++ ".join("packets"+str(i) for i in range(len(pktids)))+"\n"
suffix+="theorem allPackets_verified : verifiedPacketList 2520 allMarks allPackets=true := by\n  unfold allPackets\n  exact "
term=f"packets{len(pktids)-1}_ok"
for i in range(len(pktids)-2,-1,-1):
    term=f"append_verified _ _ _ _ packets{i}_ok ({term})"
suffix+=term+"\n"
suffix+=r"""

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
"""
write("TailAll","\n".join(f"import {x}" for x in pktids)+"\n"+suffix)
out={n.name:hashlib.sha256(n.read_bytes()).hexdigest() for n in sorted(here.glob("Tail*.lean"))}
(here/"generated-sha256.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(dict(moduli=len(marks),unique_marks=sum(map(len,marks.values())),batches=[sum(b) for b in buckets],proof_files=len(out))))
