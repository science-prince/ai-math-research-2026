from pathlib import Path
import json,hashlib
from collections import defaultdict
Q=Path("lts-research-recovery/20261226-deeper-v842-kernel-tapes")
P=Path("lts-research-recovery/20261226-deeper-v841-independent-mixed-replay")
B=(P/"GATE-MATRICES-AND-EXACT-COVER.json").read_bytes()
T=(Q/"tapes647.txt").read_bytes()
assert hashlib.sha256(B).hexdigest()=="29057951edbc1505ad6e64c38d4acf99b8309fe59f1d024dbb05ccbbdb4c5a29"
m={}; tapes={}; groups=defaultdict(list)
perm=(7,0,1,2,3,4,5,6)
for row in json.loads(B)["cells"]:
 key=(row["band"][0],row["path"]); a=row["gate"]
 m[key]=tuple(a[i][j] for i in perm for j in perm)
for line in T.decode().splitlines():
 a,b,tests,cuts,ch,t=line.split();key=(int(a),int(b))
 tapes[key]=t; groups[t].append(key)
assert len(m)==len(tapes)==647 and set(m)==set(tapes)
def test(W,tape):
 tape=bytes(ord(x)-65 for x in tape)
 def cost(p,path):
  return sum(W[8*p[a]+p[b]]-(1000000 if b<a else 0)
      for a,b in zip(path,path[1:]+path[:1]) if a!=b)
 def path(i):
  if i==len(tape):raise IndexError
  a=tape[i];j=i+a+1
  if j>len(tape):raise IndexError
  return tuple(tape[i+1:j]),j
 def rec(p,d,i):
  a=tape[i];i+=1
  if a==0:
   q,j=path(i)
   return j if q and cost(p,q)>0 else None
  if not d:return None
  ps=[]
  for _ in range(a-1):
   q,i=path(i);ps.append(q)
  for k in range(1,len(p)+1):
   v=p[:k]+(d,)+p[k:]
   if any(cost(v,(k,)+tuple(j+(j>=k) for j in q))>0 for q in ps):continue
   i=rec(v,d-1,i)
   if i is None:return None
  return i
 try:
  return rec((0,7,0,0,0,0,0,0),6,0)==len(tape)
 except IndexError:
  return False
def mins(mm):
 return tuple(map(min,zip(*mm)))
def le(a,b):
 return all(x<=y for x,y in zip(a,b))
def build(t,kk):
 if len(kk)==1:return [(m[kk[0]],t,kk,kk[0])]
 mm=mins(m[k] for k in kk)
 if any(m[k]==mm for k in kk) or test(mm,t):
  return [(mm,t,kk,kk[0])]
 # Deterministic conservative splitting; all exact subfamilies are retained.
 kk=sorted(kk,key=lambda k:(sum(m[k]),m[k],k));i=len(kk)//2
 return build(t,kk[:i])+build(t,kk[i:])
p=[]
for t,kk in groups.items():
 p+=build(t,kk)
assert sum(len(ks) for w,t,ks,k in p)==647
p.sort(key=lambda x:(sum(x[0]), len(x[1]),x[3]))
preCerts=len(p);post=[]
mapping={}
for w,t,ks,k in p:
 existing=next((id for id,data in enumerate(post) if le(data["matrix"],w)),None)
 if existing is None:
  existing=len(post)
  post.append({"id":existing,"matrix":w,"tape":t,"origin":k,"cells":[]})
 post[existing]["cells"]+=ks
 for kh in ks:assert kh not in mapping;mapping[kh]=existing
assert set(mapping)==set(m)
for row in post:
 assert row["cells"] and all(le(row["matrix"],m[k]) for k in row["cells"])
out={"evidence":"exact integer tape and matrix dominance, not Lean",
     "pins":{"coverSHA256":hashlib.sha256(B).hexdigest(),"tapesSHA256":hashlib.sha256(T).hexdigest()},
     "before":647,"distinctTapes":len(groups),"sameTapeCertificateCount":preCerts,"after":len(post),
     "beforeTapeBytes":sum(map(len,tapes.values())),"afterTapeBytes":sum(len(x["tape"]) for x in post),
     "certificates":post,"map":[[k,mapping[k]]for k in sorted(mapping)]}
p=Q/"V848-MATRIX-DOMINANCE-PLAN.json"
p.write_text(json.dumps(out,sort_keys=True,separators=(",",":"))+"\n")
print("EXACT",len(groups),"tapes",preCerts,"same-tape groups",len(post),"dominance certificates",out["beforeTapeBytes"],"to",out["afterTapeBytes"],"chars",hashlib.sha256(p.read_bytes()).hexdigest())

