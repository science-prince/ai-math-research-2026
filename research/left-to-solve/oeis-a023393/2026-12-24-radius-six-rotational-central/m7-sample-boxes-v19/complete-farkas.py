import json,sys,math,numpy as np
from scipy.optimize import linprog
from functools import lru_cache
D=json.load(open(sys.argv[1]))
a=sorted((math.atan2(y,x)%math.pi,math.sqrt(x*x+y*y)/1e6) for x,y in D["points"])
N=len(a); C=10**6; R=5013; P=3141592654; Den=10**15
@lru_cache(None)
def angle(x,y):
 x,y=sorted((x,y))
 if y-x>=2000:return 0
 if x+y<=2000:return C
 p=x*y
 k=max(0,min(C-1,int(math.acos((x*x+y*y-4000000)/(2*p))*C/math.pi)-1))
 pre=(y-x)**2*360*Den**6
 target=360*Den**6*4000000
 while k:
  v=(k*P)**2
  if pre+360*Den**4*v*p+v**3*p<=target+30*Den**2*v*v*p:return k
  k-=1
 return 0
def profile(wid, radius=R):
 return [(radius,radius) if r>=4216 else (math.floor(r)-wid,math.ceil(r)+wid) for t,r in a]
def sep(a0,a1,b0,b1):
 if a1<=b0:return min(angle(a0,b1),angle(a1,b1))
 if b1<=a0:return min(angle(b0,a1),angle(b1,a1))
 return min(angle(a,b) for a in (a0,a1) for b in (b0,b1))
def solve(wid,joint,testR=R,ord_box=None,known=None,labels=None):
 z=profile(wid,testR) if ord_box is None else ord_box
 L,H=map(list,zip(*z))
 mat=[];rhs=[]; reason=[]
 def add(d,b,why):
  row=[0]*(2*N)
  for j,v in d.items():row[j]+=v
  mat.append(row);rhs.append(b);reason.append(why)
 for i in range(N-1):
  add({i:1,i+1:-1},0,("sorted",i))
 if labels is not None:
  ri=sorted(range(N),key=lambda i:labels[i])
  for i,j in zip(ri,ri[1:]):
   add({N+i:H[i]-L[i],N+j:L[j]-H[j]},L[j]-L[i],("monotone",i,j))
 # Include the rigorous pair-radius secant in both variants.
 for i in range(N):
  for j in range(i+1,N):
   pre=L[i]**2+L[j]**2-4000000
   if pre>=0:continue
   add({N+i:L[i]**2-H[i]**2,N+j:L[j]**2-H[j]**2},pre,("squares",i,j))
 for i in range(N):
  for j in range(i+1,N):
   a0,a1,b0,b1=L[i],H[i],L[j],H[j]
   g=sep(a0,a1,b0,b1)
   slopes=[(g,0,0)]
   if joint:
    if min(a0,b0)>=2000 and max(a1-b0,b1-a0)<=2000:
     f00,f01,f10,f11=angle(a0,b0),angle(a0,b1),angle(a1,b0),angle(a1,b1)
     if max(f00,f01,f10,f11)<=C//2:
      x,y,z=f10-f00,f01-f00,f11+f00-f10-f01
      if z>=0:slopes +=[(f00,x,y),(f00-z,x+z,y+z)]
      else:slopes +=[(f00,x+z,y),(f00,x,y+z)]
    for aa,bb,cc,dd,rev in [(a0,a1,b0,b1,False),(b0,b1,a0,a1,True)]:
     if bb<=cc and cc>=2000 and dd-aa<=2000:
      v0,v1=angle(aa,dd),angle(bb,dd)
      if max(v0,v1)<=C//2:
       slopes.append((v0,0,v1-v0) if rev else (v0,v1-v0,0))
   for k,q,r in sorted(set(slopes)):
    add({i:1,j:-1,N+i:q,N+j:r},-k,("forward",i,j,k,q,r))
    add({j:1,i:-1,N+i:q,N+j:r},C-k,("reverse",i,j,k,q,r))
 bounds=[(0,0)]+[(0,C)]*(N-1)+[(0,0) if l==h else (0,1) for l,h in zip(L,H)]
 if known is not None:
  K={tuple(name):d for name,d in known}
  assert len(K)==len(known) and all(v>0 for v in K.values())
  assert all(k in reason for k in K)
  ww=[K.get(k,0) for k in reason]
 else:
  A=np.column_stack([np.array(mat,float),-np.ones(len(rhs))])
  res=linprog([0]*(2*N)+[1],A,b_ub=rhs,bounds=bounds+[(0,None)],method="highs")
  assert res.success,res.message
  ww=[round(-float(y)*10**8) for y in res.ineqlin.marginals]
 assert all(k>=0 for k in ww)
 lhs=[sum(w*row[i] for w,row in zip(ww,mat)) for i in range(2*N)]
 lo=sum(d*(ab[0] if d>=0 else ab[1]) for d,ab in zip(lhs,bounds))
 b=sum(d*w for d,w in zip(rhs,ww))
 return 0.0 if known is not None else float(res.fun),lo-b,[(reason[i],ww[i]) for i in range(len(rhs)) if ww[i]],L,H



import base64,gzip
from collections import Counter
rd=lambda s:json.loads(gzip.decompress(base64.b64decode(s)))
main,other=rd(sys.argv[2]),rd(sys.argv[3])
c=Counter();allfiles=[]
assert len(main)==len(other)
for (box,cap,n,O),(box2,cap2,n2,O2) in zip(main,other):
 assert box==box2 and not cap and not cap2
 assert sorted(O)==sorted(O2) and len({tuple(o) for o in O})==len(O)
 lo,hi=box["Lo"],box["Hi"]
 remain=[]
 certs=[]
 for o in sorted(O):
  b=[(lo[j],hi[j]) for j in o]
  score,m,cd,L,H=solve(0,True,ord_box=b)
  if m>0:certs.append((o,m,cd))
  else:remain.append(o)
 c["tested_boxes"]+=1;c["tested_orders"]+=len(O)
 c["eliminated_orders"]+=len(certs)
 if not remain:
  c["eliminated_boxes"]+=1
  allfiles.append([box,certs])
 else:c["retained_boxes"]+=1
 if c["tested_boxes"]%20==0:print("counts",json.dumps(dict(c)),flush=True)
print("counts",json.dumps(dict(c)),flush=True)
if allfiles: print("packet",base64.b64encode(gzip.compress(json.dumps(allfiles,separators=(",",":")).encode(),mtime=0)).decode())
