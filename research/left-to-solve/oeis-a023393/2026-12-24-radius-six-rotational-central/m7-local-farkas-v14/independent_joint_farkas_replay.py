import base64,collections,gzip,json,sys,time
C=1000000; PI_UP=3141592654; DEN=10**15; N=14
def main(packet):
 start=time.monotonic()
 Data=json.loads(gzip.decompress(base64.b64decode(packet)))
 ticks={}
 for x,y,k in Data["ticks"]:
  assert 0<x<=y and (x,y) not in ticks
  assert 0<=k<=C
  if k>0:
   y0=(k*PI_UP)**2;p=x*y
   assert abs(x-y)<2000 and x+y>2000 and k<=C-1
   assert 360*DEN**6*(y-x)**2+360*DEN**4*y0*p+y0**3*p<=360*DEN**6*4000000+30*DEN**2*y0*y0*p
  ticks[x,y]=k
 def w(x,y):return ticks[tuple(sorted((x,y)))]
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
   name,i,j,*extra=reason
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
 outputs=[]
 for Q in Data["boxes"]:
  B=Q["candidate_types"];anchor=Q["first"];todo=Q["priority"];assert len(todo)==7
  S=(anchor,)*7
  assert not any(x==anchor for x in todo)
  assert sorted(todo)==[i for i in range(len(B)) if i!=anchor]
  assert B[anchor]==[5013,5013]
  dct={tuple(q):(v,w) for q,v,w in Q["certs"]}
  assert len(dct)==len(Q["certs"])
  cnt=collections.Counter()
  def visit(p,k):
   cnt["states"]+=1
   if k==len(todo):
    cnt["old_survivors"]+=1
    n,costs=dct.pop(p)
    assert n==checked([B[i] for i in p],costs)>0
    cnt["integer_cuts"]+=1
    return
   s=todo[k]
   for pos in range(1,len(p)+1):
    q=p[:pos]+(s,)+p[pos:]
    cnt["trials"]+=1
    if solveOrder(q,B):visit(q,k+1)
    else:cnt["floyd_cuts"]+=1
  visit(S,0)
  assert not dct and cnt["old_survivors"]==28==cnt["integer_cuts"]
  outputs.append(dict(cnt,width=Q["width"]))
 print(json.dumps(dict(boxes=outputs,angle_rows=len(ticks),seconds=time.monotonic()-start)))
if __name__=="__main__":
 main(open(sys.argv[1],encoding="ascii").read().strip())
