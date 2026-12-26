import base64,gzip,json,sys
from collections import Counter
pkt=json.loads(gzip.decompress(base64.b64decode(sys.argv[1])))

m1=json.loads(gzip.decompress(base64.b64decode(sys.argv[2])))
m2=json.loads(gzip.decompress(base64.b64decode(sys.argv[3])))
assert len(m1)==len(m2)
for (u,c,n,p),(v,c2,n2,q) in zip(m1,m2):
 assert u==v and not(c or c2) and sorted(p)==sorted(q) and len(p)==len({tuple(x) for x in p})
asKey=lambda x:json.dumps(x,sort_keys=True)
match={asKey(x):sorted(O) for x,_,_,O in m2}
f=[];s=[]
for x,A in pkt:
 assert sorted(p for p,_,_ in A)==match[asKey(x)]
 for p,m,w in A:
  y=dict(x,order=p)
  f.append((y,m,w));s.append(y)
pkt,sample=f,s

sample_keys={json.dumps(x,sort_keys=True) for x in sample}
R=5013; C=10**6; D=10**15; P=3141592654
def corner_ok(a,b,t):
 if t<=0:return True
 if t>C:return False
 z=(t*P)**2;n=a*b
 return 360*D**6*((a-b)**2-4000000)+360*n*D**4*z-30*n*D**2*z*z+n*z**3<=0
def edge(L,H,i,j,k,a,b):
 x,X,y,Y=L[i],H[i],L[j],H[j]
 if a==b==0:
  test=lambda u,v:corner_ok(u,v,k)
  if X<=y: return 'constant' if test(x,Y) and test(X,Y) else None
  if Y<=x: return 'constant' if test(X,y) and test(X,Y) else None
  return 'constant' if all(test(u,v) for u in (x,X) for v in (y,Y)) else None
 if min(x,y)>=2000 and max(X-y,Y-x)<=2000 and all(
   corner_ok(u,v,k+a*s+b*t) for s,u in enumerate((x,X)) for t,v in enumerate((y,Y))):
  return 'bilinear'
 if a==0 and Y<=x and x>=2000 and X-y<=2000:
  if corner_ok(X,y,k) and corner_ok(X,Y,k+b):return 'one-radius'
 if b==0 and X<=y and y>=2000 and Y-x<=2000:
  if corner_ok(x,Y,k) and corner_ok(X,Y,k+a):return 'one-radius'
 raise AssertionError((x,X,y,Y,k,a,b))
C0=Counter(); margins=[]; sk=set()
for box,m,aw in pkt:
 key=json.dumps(box,sort_keys=True); assert key in sample_keys and key not in sk;sk.add(key)
 lo,hi,lab=box["Lo"],box["Hi"],box["order"];n=len(lab);assert sorted(lab)==list(range(n))
 L=[lo[i] for i in lab];H=[hi[i] for i in lab]
 assert all(1000<=l<=h<=R for l,h in zip(L,H))
 A=[0]*(2*n);B=0; kinds=set();names=set()
 for name,w in aw:
  typ,*p=name;assert w>0 and tuple(name) not in names;names.add(tuple(name))
  if typ=='sorted':
   i,=p;assert 0<=i<n-1;A[i]+=w;A[i+1]-=w
  elif typ=='monotone':
   i,j=p; assert lab[i]+1==lab[j]
   A[n+i]+=w*(H[i]-L[i]);A[n+j]-=w*(H[j]-L[j]);B+=w*(L[j]-L[i])
  elif typ=='squares':
   i,j=p;assert i<j
   A[n+i]+=w*(L[i]**2-H[i]**2);A[n+j]+=w*(L[j]**2-H[j]**2)
   B+=w*(L[i]**2+L[j]**2-4000000)
  else:
   i,j,k,a,b=p;assert i<j and typ in ('forward','reverse')
   ok=edge(L,H,i,j,k,a,b); assert ok
   A[n+i]+=w*a;A[n+j]+=w*b
   if typ=='forward':A[i]+=w;A[j]-=w;B-=w*k
   else:A[i]-=w;A[j]+=w;B+=w*(C-k)
   C0[ok]+=1;kinds.add(ok)
  C0[typ]+=1;kinds.add(typ)
 cm=sum(min(0,A[i])*C for i in range(1,n))+sum(min(0,A[n+i]) for i in range(n) if L[i]!=H[i])-B
 assert cm==m and m>0
 margins.append(m)
 for k in kinds:C0['cuts_'+k]+=1
print(json.dumps(dict(C0,sample_count=len(sample),cuts=len(sk),min_margin=min(margins),max_margin=max(margins)),sort_keys=True))