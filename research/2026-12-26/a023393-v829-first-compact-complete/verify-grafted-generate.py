from collections import Counter
from functools import cache
from hashlib import sha256
import json,sys,os
from pathlib import Path
P=Path("lts-research-recovery")
D=P/"20261226-deeper-v819-uniform-compact-probe"
O=P/"20261226-deeper-v820-kernel-compact-trees"
G=O/"verify-and-generate.py"
# Import the disjoint deterministic verification primitives without rewriting the six audited tables.
ns={}
exec(G.read_text().split("ledger=[]")[0],ns)
chart,norm,initial,exact_point,render=map(ns.get,("chart","norm","initial","exact_point","render"))
T=1000000; OUT=5013
def cut_grid(l,u,ks):
 if not ks:return [(l,u)]
 k,*ds=ks
 return (cut_grid(l,k,ds)+cut_grid(k,u,ds)) if l<k<u else cut_grid(l,u,ds)
def partners(L,U,c,u):
 if c<=u:return [U[u]]
 f,t=L[u],min(U[u],U[c])
 assert f<=t
 return [f] if f==t else [f,t]
@cache
def angle(a,b):
 assert a>0 and b>0
 if a*a+b*b<=4_000_000:return 500000
 if a*a+b*b-4_000_000>=2*a*b:return 0
 l,r=0,500000
 while l+1<r:
  m=(l+r)//2
  if exact_point(a,b,m):l=m
  else:r=m
 assert exact_point(a,b,l)
 return l
def piece(l,u,p):
 return u+2000<=p or p+2000<=l or p<=l+2000 and u<=p+2000
stats=Counter()
def joint_replay(s,L,U,C):
 L=L+[OUT]*7;U=U+[OUT]*7
 start=s[1][0];v=start;n=0;bl=[]
 for edge in s[1:]:
  assert v==edge[0]
  if len(edge)==3:
   a,z,k=edge;i,j=sorted((a,z))
   assert (a,z) in C and i<j
   k=min(k,angle(L[i],U[j]),angle(min(U[i],U[j]),U[j]))
   n+=k-T*C[a,z];v=z
   bl.append(f".single {v} {k}")
   stats["plainArcsInMixed"]+=1
  else:
   a,c,z,k=edge
   assert len(edge)==4 and (a,c) in C and (c,z) in C
   data=[]
   for p in partners(L,U,c,a):
    for q in partners(L,U,c,z):
     rows=[]
     for l,u in cut_grid(L[c],U[c],[max(0,p-2000),p+2000,max(0,q-2000),q+2000]):
      assert 0<l<=u and 0<p and 0<q and piece(l,u,p) and piece(l,u,q)
      g=[angle(l,p),angle(l,q),angle(u,p),angle(u,q)]
      k=min(k,g[0]+g[1],g[2]+g[3])
      rows.append("⟨"+",".join(map(str,g))+"⟩")
      stats["concavePieces"]+=1
     data.append("["+",".join(rows)+"]")
   n+=k-T*(C[a,c]+C[c,z]);v=z
   bl.append(f".joint {c} {v} {k} ["+",".join(data)+"]")
   stats["pairedArcs"]+=1
 assert v==start and n>0,(start,v,n,s)
 stats["mixedCycles"]+=1
 stats["mixedMin"]=min(stats.get("mixedMin",2*T),n)
 return f"(.joint {start} ["+",".join(bl)+"])"
def tree_literal(t,L,U,C):
 L0,U0=norm(L,U)
 if t[0] in (-1,7,*range(7)):
  r=render(t,L,U,C)
  stats["flatLeaves"]+=1
  return "(.flat "+r+")"
 if t[0]==-4:return joint_replay(t,L0,U0,C)
 assert t[0]==-2
 _,i,k,l,r=t
 assert L0[i]<k<U0[i]
 A=U0[:];B=L0[:];A[i]=B[i]=k
 stats["innerSplits"]+=1
 return f"(.split {i} {k} {tree_literal(l,L0,A,C)} {tree_literal(r,B,U0,C)})"
def leaves(t):
 return 1 if t[0]!=-2 else leaves(t[3])+leaves(t[4])
def box(L,U):return f"(fromArrays #{L} #{U})"
def write(n,lines):
 p=O/(n+".lean");p.write_text("\n".join(lines)+"\n")
def materialize(band,ix,key,data):
 stem=f"V825{'M'if band else 'F'}{key}"
 block=[];blocks=[];combines=[];nameBase=f"x{band}_{key}"
 q=key%36;ctr=0
 def body(t,L,U):
  nonlocal ctr
  n=ctr;ctr+=1
  label=f"{nameBase}_{n}"
  B=box(L,U);C=f"(phaseAt {q})"
  if leaves(t)<=7:
   value=tree_literal(t,L,U,chart[q])
   block.extend([f"def {label}p : MixedPlan := {value}",
     "set_option maxRecDepth 20000 in","set_option maxHeartbeats 11000000 in",
     f"private theorem {label}ok : checkedMixed {C} {B} {label}p=true := by decide +kernel",
     f"theorem {label} {{m θ : Nat → ℝ}} (p : Pose {B} {C} m θ) : False :=",
     f"  mixed_closed p {label}ok",""])
   if len(block)>=21:
    blocks.append(block[:]);block.clear()
  else:
   assert t[0]==-2
   _,i,k,l,r=t
   L0,U0=norm(L,U)
   assert L0[i]<k<U0[i]
   A=U0[:];B0=L0[:];A[i]=B0[i]=k;stats["outerSplits"]+=1
   s=body(l,L0,A);tt=body(r,B0,U0)
   combines.extend([f"theorem {label} {{m θ : Nat → ℝ}} (p : Pose {B} {C} m θ) : False := by",
     f"  rcases closed_pose_split (normalized_pose p) {i} {k} with L|R",
     f"  · exact {s} (pose_box L (in_same_box (by decide +kernel) L.box))",
     f"  · exact {tt} (pose_box R (in_same_box (by decide +kernel) R.box))",""])
  return label
 label=body(data,*initial(band,ix))
 if block:blocks.append(block)
 o=["namespace A023393CompactMixed","open A023393CoarseInventory A023393CoarseCycles",
     "open A023393CoarseRefinement A023393CompactUniform A023393LiteralCover",""]
 deps=[]
 for i,g in enumerate(blocks):
  n=f"{stem}Part{i}";deps.append(n);write(n,["import V824MixedRoute",*o,*g,"end A023393CompactMixed"])
 want=("middleAt"if band else "rawAt")+f" {ix}"
 write(stem,[*["import "+n for n in deps],*o,*combines,
   f"theorem final_{band}_{key} {{m θ : Nat → ℝ}} (p : Pose ({want}) (phaseAt {q}) m θ) : False :=",
   f"  {label} (pose_box p (in_same_box (by decide +kernel) p.box))",
   "end A023393CompactMixed",f"#print axioms A023393CompactMixed.final_{band}_{key}"])
 return [*deps,stem]
entries=[]
for band in (1,0):
 for key in (65,71,64,70):
  f=D/f"{'grafted' if key in (64,70) else 'grouped'}-{band}-{key}.json";raw=f.read_bytes()
  r=json.loads(raw);assert r["key"]==[1,key%36] and r["stat"][3]==0
  stats.clear();n=materialize(band,1,key,r["tree"])
  assert stats["flatLeaves"]+stats["mixedCycles"]==r["stat"][1]
  assert stats["innerSplits"]+stats["outerSplits"]+1==r["stat"][1]
  entries.append(dict(band=band,key=key,payloadSHA256=sha256(raw).hexdigest(),
    modules=n,totalSourceBytes=sum((O/(m+".lean")).stat().st_size for m in n),**stats))
(O/"EXACT-GROUP-COMPACT-REPLAY.json").write_text(json.dumps(entries,indent=2,sort_keys=True)+"\n")
print(json.dumps([{**e,"modules":len(e["modules"])} for e in entries],sort_keys=True))
