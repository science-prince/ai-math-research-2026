from pathlib import Path
import hashlib,json,collections
Q=Path("lts-research-recovery/20261226-deeper-v842-kernel-tapes")
def sha(r):return hashlib.sha256(r).hexdigest()
B=(Q/"V848-MATRIX-DOMINANCE-PLAN.json").read_bytes()
T=(Q/"V855-MODE0-TAPES.txt").read_bytes()
assert sha(B)=="112edc9627f01a44f1e16be6c3dfcffff7d79f2448a076e73d349210017aa276"
assert sha(T)=="12a85b99ed480bf84e87ed95c37169048b46c3f3752c3115cdabb11ba8d34e92"
g=json.loads(B)
tapes={int(a.split()[0]):a.split()[-1]for a in T.decode().splitlines()}
assert len(tapes)==308
upper=[i*8+j for i in range(8)for j in range(i,8)]
BASE=(0,7,0,0,0,0,0,0)
def dot(W,S):
 return sum(W[k] for k in S[1:])-1000000*S[0]
def signature(p,path):
 pairs=[];desc=0
 for i,j in zip(path,path[1:]+path[:1]):
  if i==j:continue
  desc+=j<i
  a,b=sorted((p[i],p[j]));pairs.append(a*8+b)
 return (desc,*sorted(pairs))
def collect(W,T):
 T=tuple(ord(c)-65 for c in T);counts=collections.Counter()
 def f(p,todo,k):
  d=T[k];k+=1
  if d==0:
   l=T[k]+k+1;q=T[k+1:l]
   S=signature(p,q)
   assert dot(W,S)>0
   counts[S]+=1
   return l
  x=T[k];k+=1
  assert x in todo
  todo=todo-{x}; tails=[]
  for _ in range(d-1):
   l=k+T[k]+1;tails.append(T[k+1:l]);k=l
  for i in range(1,len(p)+1):
   z=T[k];k+=1;q=p[:i]+(x,)+p[i:]
   if z:
    cut=(i,)+tuple(j+(j>=i)for j in tails[z-1])
    S=signature(q,cut)
    assert dot(W,S)>0
    counts[S]+=1
   else:k=f(q,todo,k)
  return k
 assert f(BASE,set(range(1,7)),0)==len(T)
 return sorted(counts,key=lambda s:(dot(W,s),s)),sum(counts.values())
mat={};cells={};sig={};cover={};basecuts=0
for row in g["certificates"]:
 i=row["id"];mat[i]=tuple(row["matrix"])
 assert all(mat[i][8*a+b]==mat[i][8*b+a]for a in range(8)for b in range(8))
 cells[i]=[tuple(k)for k in row["cells"]]
 sig[i],n=collect(mat[i],tapes[i]);basecuts+=n
 cover[i]=[i]
initial=sum(map(len,sig.values()))
active=set(mat);attempts=0;merges=[]
# For candidate B only the actual cost of each used signed walk matters; identical
# order tapes are not required. We only ever lower a matrix entry, never a radius.
rank=sorted(active,key=lambda i:(len(tapes[i])/(1+len(cells[i])),i))
for a in rank:
 if a not in active:continue
 while True:
  A=mat[a]
  def loss(b):
   B=mat[b]
   return sum(max(0,A[j]-B[j])for j in upper),len(tapes[b]),b
  neighbors=sorted(active-{a},key=loss)[:36]
  done=False
  for b in neighbors:
   W=tuple(min(x,y)for x,y in zip(A,mat[b]));attempts+=1
   if any(dot(W,S)<=0 for S in sig[a]):continue
   mat[a]=W
   cover[a]+=cover[b];cells[a]+=cells[b];active.remove(b)
   merges.append([a,b,len(sig[a]),len(cells[a])])
   done=True;break
  if not done:break
rows=[]
for a in sorted(active):
 assert all(dot(mat[a],r)>0 for r in sig[a])
 assert all(all(x<=y for x,y in zip(mat[a],g["certificates"][i]["matrix"])) for i in cover[a])
 rows.append(dict(id=a,originalGroups=sorted(cover[a]),cells=sorted(cells[a]),commonMatrix=mat[a],
      signatureCount=len(sig[a]),tapeDigits=len(tapes[a]),minTicks=min(dot(mat[a],S)for S in sig[a])))
assert sorted(i for r in rows for i in r["originalGroups"])==list(range(308))
assert len({tuple(k)for z in rows for k in z["cells"]})==647 and sum(len(z["cells"])for z in rows)==647
m=dict(scope="exact integer verified fixed-tape cross-family matrix minima; no new Lean claims",
   inputSHA256={"V848-MATRIX-DOMINANCE-PLAN.json":sha(B),"V855-MODE0-TAPES.txt":sha(T)},
   sourceGroups=308,resultGroups=len(rows),baseWitnessRows=basecuts,baseUniqueSignatures=initial,
   resultSignatures=sum(z["signatureCount"]for z in rows),
   resultTapeDigits=sum(z["tapeDigits"]for z in rows),attempts=attempts,
   merges=merges,groups=rows)
p=Q/"V863-CROSS-FAMILY-EXACT-PLAN.json"
z=json.dumps(m,sort_keys=True,separators=(",",":"))+"\n"
if p.exists():assert p.read_text()==z,p
else:p.write_text(z)
print({k:v for k,v in m.items() if k not in ("groups","merges")},sha(p.read_bytes()))

