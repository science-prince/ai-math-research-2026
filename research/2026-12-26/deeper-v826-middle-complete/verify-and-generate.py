from collections import Counter
from functools import cache
from hashlib import sha256
import json,sys,re
from math import isqrt
from pathlib import Path
P=Path("lts-research-recovery")
D=P/"20261226-deeper-v819-uniform-compact-probe"
O=P/"20261226-deeper-v820-kernel-compact-trees"
O.mkdir(exist_ok=True)
ct=(D/"charts.txt").read_text().splitlines()
assert len(ct)==72
chart=[]
for k in range(36):
 w={}
 for j in (0,1):
  n,*v=map(int,ct[2*k+j].split())
  assert n==len(v) and len(set(v))==n
  for x,a in enumerate(v):
   for z in v[x+1:]:
    assert w.get((a,z),0)==0
    w[a,z]=0
    w[z,a]=1
 assert len(w)==154
 chart.append(w)
S=4000000;T=1000000;O2=5013
PD=10**15;PN=3141592654
@cache
def exact_point(x,y,k):
 assert 0<x and 0<y and 0<=k<=500000
 if k==0:return True
 # Exact upper endpoint for π; drop all discovery arithmetic.
 t=k*PN;a=t*t;b=PD*PD
 lower=720*b**3-360*a*b*b+30*a*a*b-a**3
 return max(0,x*x+y*y-S)*(720*b**3)<=2*x*y*lower
def initial(b,i):
 return ([1000 if i<3 else 1200,[1414,1550,1700][i%3],2193,2635,2828,3113,3740 if b==0 else 3785],
         [1200 if i<3 else 1420,[1550,1700,1850][i%3],3034 if b==0 else 3031,3107 if b==0 else 3090,3195 if b==0 else 3183,3195 if b==0 else 3183,3785 if b==0 else 3793])
def norm(L,U):
 U=[min(U[i:])for i in range(7)]
 L=L[:]
 L[0]=max(L[0],isqrt(max(0,S-U[1]**2)))
 L[1]=max(L[1],isqrt(max(0,S-U[0]**2)))
 return [max(L[:i+1])for i in range(7)],U
ctr=Counter()
def render(c,L,U,C):
 L,U=norm(L,U);t=c[0]
 if t==-1:
  u=c[1];v=u
  code=[];score=0
  assert len(c)>=6 and len(c)%2==0
  l=L+[O2]*7;h=U+[O2]*7
  for z,k in zip(c[2::2],c[3::2]):
   i,j=sorted((u,z))
   assert (u,z) in C and 0<l[i]<=h[i]<=h[j] and (not k or
      exact_point(l[i],h[j],k) and exact_point(h[i],h[j],k))
   score+=k-T*C[u,z]
   code.append(z*500001+k)
   u=z;ctr["edges"]+=1
  assert score>0 and u==v
  ctr["least"]=min(ctr.get("least",2*T),score)
  ctr["cycles"]+=1
  return f"(.cycle {v} [{','.join(map(str,code))}])"
 if t==-2:
  _,i,k,l,r=c
  assert L[i]<k<U[i]
  gl=U[:];gu=L[:]
  gl[i]=gu[i]=k;ctr["splits"]+=1
  return f"(.split {i} {k} {render(l,L,gl,C)} {render(r,gu,U,C)})"
 if t==7:
  assert U[0]**2+U[1]**2<S
  ctr["radialEmpty"]+=1
  return ".radial"
 assert 0<=t<7 and U[t]<L[t]
 ctr["orderEmpty"]+=1
 return f"(.order {t})"
ledger=[]
for band in (0,1):
 ctr.clear()
 p=D/f"probe-band{band}.jsonl"
 j=[json.loads(s)for s in p.read_text().splitlines()]
 assert [tuple(x["key"])for x in j]==[(i,q)for i in range(6)for q in range(36)]
 assert {tuple(x["key"])for x in j if x["stat"][3]}=={(1,k)for k in (28,29,34,35)}
 for i in range(6):
  ls=[]
  for r in j[36*i:36*(i+1)]:
   _,q=r["key"]
   if r["stat"][3]:
    ctr["unresolvedRoots"]+=1
    ls.append(".unresolved")
    continue
   ctr["coveredRoots"]+=1
   ls.append(render(r["tree"],*initial(band,i),chart[q]))
  name=f"table{band}_{i}"
  m=f"check{band}_{i}"
  close=f"close{band}_{i}"
  box=("rawAt"if band==0 else "middleAt")+f" {i}"
  lean=["import V820CompactCore","namespace A023393CompactUniform",
    "open A023393CoarseInventory A023393CoarseCycles",
    f"def {name} : Array Plan := #[\n  "+",\n  ".join(ls)+"]",
    "set_option maxRecDepth 22000 in","set_option maxHeartbeats 18000000 in",
    f"theorem {m} : (List.finRange 36).all (fun q => almostFull {i} q ||",
    f"    checked (phaseAt q) ({box}) ({name}[q.val]?.getD .unresolved))=true := by decide +kernel",
    f"theorem {close} (q : Fin 36) (non : almostFull {i} q=false) {{m θ : Nat→ℝ}}",
    f"    (P : Pose ({box}) (phaseAt q) m θ) : False := by",
    f"  have a := List.all_eq_true.mp {m} q (List.mem_finRange q)",
    "  rw [non,Bool.false_or] at a","  exact compact_closed P a",
    "end A023393CompactUniform",f"#print axioms A023393CompactUniform.{close}",""]
  # Split the kernel computation into fixed 4-chart blocks, rather than one 36-chart normalization.
  predicate=f"(fun q => almostFull {i} q || checked (phaseAt q) ({box}) ({name}[q.val]?.getD .unresolved))"
  pr=[]
  for k in range(9):
   row=','.join(map(str,range(4*k,4*k+4)))
   pr+=[f"private def grp{k} : List (Fin 36) := [{row}]",
        "set_option maxRecDepth 20000 in","set_option maxHeartbeats 12000000 in",
        f"private theorem ctl{k} : grp{k}.all {predicate}=true := by decide +kernel"]
  gr=" ++ ".join(f"grp{k}" for k in range(9))
  ct=','.join(f"ctl{k}" for k in range(9))
  pr+=[f"theorem {m} : (List.finRange 36).all {predicate}=true := by",
       f"  have E : List.finRange 36 = {gr} := by decide +kernel",
       f"  simp only [E,List.all_append,{ct},Bool.and_self]"]
  oldStart=next(k for k,t in enumerate(lean)if t.startswith("set_option maxRecDepth"))
  oldEnd=next(k for k,t in enumerate(lean)if t.startswith(f"theorem {close} "))
  lean[oldStart:oldEnd]=pr
  (O/f"V820Band{band}Box{i}.lean").write_text("\n".join(lean))
 ledger.append(dict(band=band,**ctr,payloadSHA256=sha256(p.read_bytes()).hexdigest()))
assert all(d["coveredRoots"]==212 and d["unresolvedRoots"]==4 for d in ledger)
(O/"EXACT-LEAF-REPLAY.json").write_text(json.dumps(ledger,sort_keys=True,indent=2)+"\n")
print(json.dumps(ledger))
