import base64,collections,gzip,json,sys,time
C=1000000; PI_UP=3141592654; DEN=10**15; N=14
def main(mode,meta,packet=None):
 start=time.monotonic()
 import math
 from functools import lru_cache
 Data=json.loads(meta)
 checked_rows=set()
 @lru_cache(None)
 def s(x,y):
  assert 0<x<=y and x+y>2000
  if y-x>=2000:
   checked_rows.add((x,y,0));return 0
  k=max(0,min(C-1,int(math.acos((x*x+y*y-4000000)/(2*x*y))*C/math.pi)-1))
  p=x*y
  def valid(k):
   z=(k*PI_UP)**2
   return 360*DEN**6*(y-x)**2+360*DEN**4*z*p+z**3*p<=360*DEN**6*4000000+30*DEN**2*z*z*p
  while k and not valid(k): k-=1
  assert k==0 or valid(k)
  checked_rows.add((x,y,k))
  return k
 def w(x,y):return s(*sorted((x,y)))
 def sep(A,B):
  x,X=A;y,Y=B
  if X<=y:return min(w(x,Y),w(X,Y))
  if Y<=x:return min(w(y,X),w(Y,X))
  return min(w(i,j) for i in (x,X) for j in (y,Y))
 def solveOrder(order,B):
  M=[[0 if i==j else sep(B[p],B[q])-(C if i>j else 0) for j,q in enumerate(order)] for i,p in enumerate(order)]
  K=len(M)
  for k in range(K):
   for i in range(K):
    for j in range(K):M[i][j]=max(M[i][j],M[i][k]+M[k][j])
   if any(M[i][i]>0 for i in range(K)):return False
  return True
 def radiusRows(B,i,j):
  x,X=B[i];y,Y=B[j]
  S={(sep(B[i],B[j]),0,0)}
  if min(x,y)>=2000 and max(X-y,Y-x)<=2000:
   a,b,c,d=w(x,y),w(x,Y),w(X,y),w(X,Y)
   if max(a,b,c,d)<=C//2:
    p,q,r=c-a,b-a,d+a-c-b
    if r>=0:S|={(a,p,q),(a-r,p+r,q+r)}
    else:S|={(a,p+r,q),(a,p,q+r)}
  for A,AA,B0,BB,rev in [(x,X,y,Y,False),(y,Y,x,X,True)]:
   if AA<=B0 and B0>=2000 and BB-A<=2000:
    a,b=w(A,BB),w(AA,BB)
    if max(a,b)<=C//2:S.add((a,0,b-a) if rev else (a,b-a,0))
  return S
 def checked(B,costs):
  coeff=[0]*(2*N);bound=0; used=set()
  for reason,witness in costs:
   assert 0<witness and tuple(reason) not in used
   used.add(tuple(reason))
   if reason[0]=='sorted':
    name,i=reason;j=i+1;extra=[]
   else:name,i,j,*extra=reason
   assert 0<=i<j<N
   if name in ["forward","reverse"]:
    k,q,r=extra
    assert tuple(extra) in radiusRows(B,i,j)
    coeff[N+i]+=q*witness;coeff[N+j]+=r*witness
    if name=="forward":
     coeff[i]+=witness;coeff[j]-=witness;bound-=k*witness
    else:
     coeff[i]-=witness;coeff[j]+=witness;bound+=(C-k)*witness
   elif name=="squares":
    x,X=B[i];y,Y=B[j];assert not extra
    coeff[N+i]+=(x*x-X*X)*witness;coeff[N+j]+=(y*y-Y*Y)*witness
    bound+=(x*x+y*y-4000000)*witness
   elif name=="sorted":
    assert j==i+1 and not extra
    coeff[i]+=witness;coeff[j]-=witness
   else:raise AssertionError(name)
  # All angle coordinates, except the fixed anchor at zero, lie in [0,C].
  lower=sum(min(0,c*C) for c in coeff[1:N])
  # Interval fractions lie in [0,1]; the fraction for an exact radius is set to zero.
  lower+=sum(min(0,coeff[N+i]) for i in range(N) if B[i][0]!=B[i][1])
  return lower-bound

 def canon(q):
  return min(p[k:]+p[:k] for p in (q,q[::-1]) for k in range(len(q)))
 B=Data["types"];first=len(B)-1;priority=Data["orders"]
 assert B[first]==[5013,5013] and sorted(priority)==list(range(first))
 S=(first,)*7

 if mode=='census':
  old=collections.Counter()
  recovered=collections.Counter()
  def census(p,k):
   old["prefixes"]+=1
   if k==len(priority):
    old["old_survivors"]+=1
    recovered[canon(p)]+=1
    return
   x=priority[k]
   for g in range(1,len(p)+1):
    C1=p[:g]+(x,)+p[g:]
    old["trials"]+=1
    if solveOrder(C1,B):census(C1,k+1)
    else:old["cuts"]+=1
  census(S,0)
  assert set(recovered)=={tuple(x) for x in Data['shapes']} and dict(old)==Data['order_sum']
  print(json.dumps(dict(exact_order_census=dict(old),shape_count=len(recovered),multiplicities=list(recovered.values()),verified_angle_rows=len(checked_rows),seconds=time.monotonic()-start)))
  return

 assert mode=='tree' and packet is not None
 Q=json.loads(gzip.decompress(base64.b64decode(packet)))
 assert Q['shape'] in Data['shapes']
 D={tuple(Q['shape']):Q['tree']}
 ct=collections.Counter()
 def replay(t,box):
  ct["nodes"]+=1
  if t[0]=="f":
   ids=tuple(range(len(box)))
   assert not solveOrder(ids,box)
   ct["floyd"]+=1;return
  if t[0]=="l":
   _,v,w=t
   assert v==checked(box,w)>0
   ct["farkas"]+=1;return
  assert t[0]=="s"
  _,i,p,left,right=t
  a,b=box[i];assert a<p<b
  replay(left,box[:i]+((a,p),)+box[i+1:])
  replay(right,box[:i]+((p,b),)+box[i+1:])
 for q,t in D.items():
  replay(t,tuple(B[i] for i in q))
 print(json.dumps(dict(shape=Q['shape'],width=max(b-a for a,b in B),tree=dict(ct),verified_angle_rows=len(checked_rows),seconds=time.monotonic()-start)))
if __name__=="__main__":
 mode=sys.argv[1]
 meta=open(sys.argv[2],encoding="utf8").read()
 main(mode,meta,open(sys.argv[3],encoding="ascii").read().strip() if mode=="tree" else None)
