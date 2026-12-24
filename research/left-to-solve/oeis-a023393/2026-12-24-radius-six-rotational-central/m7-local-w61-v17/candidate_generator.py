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
def solve(wid,joint,testR=R,ord_box=None,known=None):
 z=profile(wid,testR) if ord_box is None else ord_box
 L,H=map(list,zip(*z))
 mat=[];rhs=[]; reason=[]
 def add(d,b,why):
  row=[0]*(2*N)
  for j,v in d.items():row[j]+=v
  mat.append(row);rhs.append(b);reason.append(why)
 for i in range(N-1):
  add({i:1,i+1:-1},0,("sorted",i))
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

from collections import Counter
def enumerate_orders(wid,radius=R):
 z=profile(wid,radius); types=sorted(set(z))
 labs=[types.index(x) for x in z];ids=set(labs);first=types.index((radius,radius))
 W=[[sep(*x,*y) for y in types] for x in types]
 x=sorted((k for k in labs),key=lambda t:-sum(W[t][j] for j in labs));x=[v for v in x if v!=first]
 stats=Counter();survs=[]
 def rec(B,p,k):
  stats["prefixes"]+=1
  if k==len(x):survs.append(p);return
  n=len(p);Y=x[k];w=[W[Y][j] for j in p];last=None
  for g in range(1,n+1):
   pp=p[:g]+(Y,)+p[g:]
   if pp==last:continue
   last=pp
   l=[w[j]-(C if j>=g else 0) for j in range(n)]
   r=[w[j]-(C if j<g else 0) for j in range(n)]
   stats["tries"]+=1
   if any(r[i]+B[i][j]+l[j]>0 for i in range(n) for j in range(n)):
    stats["cuts"]+=1;continue
   v=[max(B[i][j]+l[j] for j in range(n)) for i in range(n)]
   u=[max(r[j]+B[j][i] for j in range(n)) for i in range(n)]
   G=[list(max(B[i][j],v[i]+u[j]) for j in range(n)) for i in range(n)]
   H=[G[i][:g]+[v[i]]+G[i][g:] for i in range(n)]
   mat=H[:g]+[u[:g]+[0]+u[g:]]+H[g:]
   rec(mat,pp,k+1)
 count=labs.count(first)
 seed=tuple([first]*count)
 a=W[first][first]
 B=[[0 if i==j else a-(C if j<i else 0) for j in range(count)] for i in range(count)]
 for k in range(count):
  for i in range(count):
   for j in range(count):B[i][j]=max(B[i][j],B[i][k]+B[k][j])
 assert all(B[i][i]==0 for i in range(count))
 rec(B,seed,0)
 solved=[];remaining=[]
 for cand in survs:
  obs=[types[i] for i in cand];s=solve(wid,True,testR=radius,ord_box=obs)
  if s[1]>0:
   t=solve(wid,True,testR=radius,ord_box=obs,known=s[2])
   assert s[1]==t[1]>0
   solved.append((cand,s[1],s[2]))
  else:remaining.append((cand,s[0]))
 assert len(survs)==len(solved)+len(remaining)
 assert len(set(survs))==len(survs)
 print("summary",json.dumps(dict(stats,radius=radius,width=wid,old_survivors=len(survs),joint_cuts=len(solved),joint_survivors=len(remaining),candidate_types=types,priority=x,first=first)),flush=True)
 if len(remaining)==0 and solved:print("exact",json.dumps(dict(certs=solved)),flush=True)

def boxsep(a,b):return sep(*a,*b)
TIME_LIMIT=430.0
MAX_NODES=26000
import time
start=time.monotonic()
def order_ok(B):
 M=[[0 if i==j else boxsep(x,y)-(C if i>j else 0) for j,y in enumerate(B)] for i,x in enumerate(B)]
 for k in range(N):
  for i in range(N):
   for j in range(N):M[i][j]=max(M[i][j],M[i][k]+M[k][j])
  if any(M[i][i]>0 for i in range(N)):return False
 return True
def canonical(x):
 q=tuple(x)
 return min(z[k:]+z[:k] for z in [q,q[::-1]] for k in range(len(z)))
def all_orders(types,first,priority):
 W=[[boxsep(i,j) for j in types]for i in types];A=(first,)*7; d=W[first][first]
 B=[[d*((j-i)%7)-(C if j<i else 0) for j in range(7)] for i in range(7)]
 st=Counter();all_={}
 def rec(D,p,k):
  st["prefixes"]+=1
  if st["prefixes"]>300000:raise RuntimeError("order census cap")
  if k==len(priority):
   q=canonical(p);all_[q]=all_.get(q,0)+1
   st["old_survivors"]+=1;return
  n=len(p);jtype=priority[k];ws=[W[i][jtype] for i in p]
  for g in range(1,n+1):
   st["trials"]+=1
   L=[ws[i]-(C if i>=g else 0) for i in range(n)]
   R=[ws[i]-(C if i<g else 0) for i in range(n)]
   if any(R[i]+D[i][j]+L[j]>0 for i in range(n) for j in range(n)):
    st["cuts"]+=1;continue
   V=[max(D[i][j]+L[j] for j in range(n)) for i in range(n)]
   U=[max(R[j]+D[j][i] for j in range(n)) for i in range(n)]
   S=[list(max(D[i][j],V[i]+U[j]) for j in range(n)) for i in range(n)]
   T=[S[i][:g]+[V[i]]+S[i][g:] for i in range(n)]
   Z=T[:g]+[U[:g]+[0]+U[g:]]+T[g:]
   rec(Z,p[:g]+(jtype,)+p[g:],k+1)
 rec(B,A,0)
 return dict(st),all_
def narrowed(order,types):
 B=tuple(types[i] for i in order)
 counts=Counter();openbox=None
 def visit(B):
  nonlocal openbox
  counts["nodes"]+=1
  if counts["nodes"]>MAX_NODES or time.monotonic()-start>TIME_LIMIT:
   openbox=B;return ["limit"]
  if not order_ok(B):
   counts["floyd"]+=1
   return ["f"]
  val=solve(777,True,ord_box=B)
  if val[1]>0:
   counts["farkas"]+=1
   assert val[1]==solve(777,True,ord_box=B,known=val[2])[1]
   return ["l",val[1],val[2]]
  w=[b-a for a,b in B]
  i=max(range(N),key=lambda i:w[i])
  if w[i]<=1:
   openbox=B;return ["stalled"]
  a,b=B[i];q=(a+b)//2
  Q=visit(B[:i]+((a,q),)+B[i+1:])
  if openbox:return Q
  return ["s",i,q,Q,visit(B[:i]+((q,b),)+B[i+1:])]
 tree=visit(B)
 return dict(counts,widths=[b-a for a,b in B],complete=openbox is None,openbox=openbox),tree
for d in [30]:
 z=profile(d);types=sorted(set(z));labs=[types.index(t) for t in z];first=types.index((R,R))
 order=[i for i in labs if i!=first]
 order.sort(key=lambda x:-sum(boxsep(types[x],types[i]) for i in labs))
 stats,structs=all_orders(types,first,order)
 print("orders",json.dumps(dict(d=d,stats=stats,n=len(structs),priority=order,types=types)),flush=True)
 certified=[]
 for ord_,mult in structs.items():
  meta,t=narrowed(ord_,types)
  print("shape",json.dumps(dict(d=d,shape=ord_,multiplicity=mult,**meta)),flush=True)
  if not meta["complete"]:break
  certified.append((ord_,t))
  import gzip,base64
  J=json.dumps(dict(shape=ord_,tree=t),separators=(",",":")).encode()
  print("shape_packet",len(certified),base64.b64encode(gzip.compress(J,mtime=0)).decode(),flush=True)
 if len(certified)==len(structs):
  import gzip,base64
  raw=json.dumps(dict(types=types,order_sum=stats,orders=order,certificates=certified),separators=(",",":")).encode()
  print("all_shapes_certified",d,len(certified),len(raw),flush=True)
