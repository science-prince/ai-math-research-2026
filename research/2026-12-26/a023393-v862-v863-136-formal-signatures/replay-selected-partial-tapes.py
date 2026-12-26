from pathlib import Path
import hashlib,json,sys
Q=Path("lts-research-recovery/20261226-deeper-v842-kernel-tapes")
G=(Q/"V848-MATRIX-DOMINANCE-PLAN.json").read_bytes()
assert hashlib.sha256(G).hexdigest()=="112edc9627f01a44f1e16be6c3dfcffff7d79f2448a076e73d349210017aa276"
g=json.loads(G)
M=[g["certificates"][i]["matrix"] for i in range(308)]
BASE=(0,7,0,0,0,0,0,0)
def replay(W,T):
 T=tuple(ord(c)-65 for c in T)
 assert T and min(T)>=0 and max(T)<16
 cnt=[0,0,0]   # nodes, successful witnesses, successful signed walk edges
 lower=100000000
 def walk(p,path):
  nonlocal lower
  assert path and min(path)>=0 and max(path)<len(p)
  v=sum(W[p[i]*8+p[j]]-(1000000 if j<i else 0) for i,j in zip(path,path[1:]+path[:1]) if i!=j)
  assert v>0,(p,path,v)
  cnt[1]+=1;cnt[2]+=len(path);lower=min(lower,v)
 def read(p,todo,k):
  cnt[0]+=1
  d=T[k];k+=1
  if d==0:
   j=T[k];u=k+j+1
   assert u<=len(T);walk(p,T[k+1:u])
   return u
  x=T[k];k+=1
  assert x in todo
  todo=todo-{x}; tails=[]
  for _ in range(d-1):
   j=T[k];tail=T[k+1:k+1+j]
   assert len(tail)==j and all(i<len(p) for i in tail)
   tails.append(tail);k=k+j+1
  for i in range(1,len(p)+1):
   t=T[k];k+=1
   q=p[:i]+(x,)+p[i:]
   if t:
    assert t<=len(tails)
    walk(q,(i,)+tuple(j+(j>=i)for j in tails[t-1]))
   else:k=read(q,todo,k)
  return k
 assert read(BASE,set(range(1,7)),0)==len(T)
 return cnt+[lower]
out={}
for opt in sys.argv[1:]:
 path=Q/(f"V855-MODE{opt}-TAPES.txt" if opt in {"0","1"} else f"V858-MODE{opt}-TAPES.txt")
 raw=path.read_bytes(); seen=set(); rows=[]
 raw0=raw
 if opt=='2' and not raw.endswith(b'\n'):raw=raw[:raw.rfind(b'\n')+1]
 for ln in raw.decode().splitlines():
  i,_,_,_,t=ln.split();i=int(i)
  assert i not in seen;seen.add(i)
  rows.append([i,len(t),*replay(M[i],t)])
 assert seen==set(range(308) if opt!='2' else range(len(rows)))
 if opt=='2': assert 0<len(rows)<308 and len(raw)<len(raw0)
 out[opt]={"sha256":hashlib.sha256(raw).hexdigest(),"untrimmedSHA256":hashlib.sha256(raw0).hexdigest(),"certs":len(rows),"tokens":sum(x[1]for x in rows),
           "nodes":sum(x[2]for x in rows),"cuts":sum(x[3]for x in rows),"signedEdges":sum(x[4]for x in rows),
           "minimumExactMarginTicks":min(x[5]for x in rows),"byGroup":sorted(rows)}
paths=Q/("V855-INDEPENDENT-SELECTED-MODES-"+''.join(sys.argv[1:])+".json")
data=json.dumps(out,sort_keys=True,separators=(",",":"))+"\n"
if paths.exists():assert paths.read_text()==data,paths
else:paths.write_text(data)
for k,v in out.items(): print(k, {a:b for a,b in v.items() if a!="byGroup"})

