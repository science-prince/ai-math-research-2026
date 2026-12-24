from hashlib import sha256
from time import monotonic
pairs=[(0,7),(0,8),(1,2),(1,7),(1,8),(2,5),(2,6),(2,7),(3,8),(4,7),(5,7),(5,8),(6,8),(7,8)]
MAXRUN=16
t0=monotonic()
for D in pairs:
 banned=m0,m1=map(str,D)
 states=[(0,-1,0)]; p=1; hist=[]; results=set(); tried=0; worst=0; sha=sha256()
 for k in range(1,401):
  updated=[]
  for u,l,r in states:
   for d in D:
    q=r+(d!=l)
    if q>MAXRUN:continue
    tried+=1
    v=u+p*d; s=v*v; c=s*v
    if s//p%10 in D or c//p%10 in D:continue
    updated.append((v,d,q))
    if q>=2 and v>=p:
      sv=str(s)
      if m0 not in sv and m1 not in sv:
        cv=str(c)
        if m0 not in cv and m1 not in cv:results.add(v)
  sha.update(str((k,len(updated))).encode())
  hist.append(len(updated))
  if not updated or len(updated)>300000 or tried>2500000:break
  states=updated;p*=10
 print(D,'closed' if not updated else 'CAP',k,'total',sum(hist),'tried',tried,'peak',max(hist),'res',sorted(results),'sha',sha.hexdigest(),flush=True)
print('elapsed',monotonic()-t0)
