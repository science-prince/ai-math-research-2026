
import json,sys,math
G=json.loads(sys.argv[1]);V=G['v'];J=G['J'];T=10**6;P=3141592654;S=10**15
assert V==3235 and J==1999 and J*V>=V*V-4000000>(J-1)*V
assert 5*G['d']>T and 3*G['e']>T
m=0
def angle(a,b,k):
 global m
 if not k:return
 assert 0<a<=b and 0<k*P<3141592653*T
 z=(k*P)**2; m+=1
 assert (360*S**4*z-30*S**2*z*z+z*z*z)*a*b<=360*S**6*(4000000-(b-a)**2)
angle(V,V,G['d']);angle(1000,J,G['e']);angle(J,J,G['e'])
it=iter(G['records']);basis=[0,2,0,0,0];scopes=[1,2,3,5]
best=T;leaves=nodes=cuts=0
def rec(L,H):
 global best,leaves,nodes,cuts
 Y=next(it);nodes+=1;typ,lo,hi,*v=Y
 L=L.copy();H=H.copy()
 fp=lambda x:math.isqrt(max(0,x))
 L[0]=max(L[0],fp(4000000-H[1]*H[1]))
 L[1]=max(L[1],L[0],fp(4000000-H[0]*H[0]))
 H[0]=min(H[0],H[1])
 assert (L,H)==(lo,hi)
 if typ=="B":
  i,q=v;assert L[i]<q<H[i]
  A=L.copy();B=H.copy();A[i]=q;B[i]=q
  rec(A,H);rec(L,B);return
 if typ=="pyth":
  assert any(l>h for l,h in zip(L,H)) or H[0]**2+H[1]**2<4000000
  return
 assert typ=="A"
 leaves+=1
 W,C=v;assert W[0][0]==G['d']
 for i in [0,1]:
  k=W[0][i+1];assert k==W[i+1][0]
  angle(L[i],V,k);angle(H[i],V,k)
 k=W[1][2];assert k==W[2][1]
 angle(L[0],H[1],k);angle(min(H),H[1],k)
 assert sorted(c[0] for c in C)==scopes
 for g,p,w in C:
  z=basis[:g]+[1]+basis[g:]
  assert min(p)>=0 and max(p)<6
  m0=sum((W[z[i]][z[j]]-(T if i>j else 0)) if i!=j else 0 for i,j in zip(p,p[1:]+p[:1]))
  assert m0==w and m0>0
  best=min(m0,best);cuts+=1
rec([1000,1000],[J,J])
assert next(it,None) is None
print(json.dumps({'radial_nodes':nodes,'angular_boxes':leaves,'closed_cycles':cuts,'min_ticks':best,'Taylor_rows':m,
 'allowed_insertion_gap_zero_indexed':4,'forbidden_insertion_indices':scopes}))
