from itertools import product,combinations
from collections import Counter
F=list(product(range(3),repeat=3))
e,h,x,y=(0,0,0),(0,0,1),(1,0,0),(0,1,0)
def mul(g,u):
 a,b,c=g; d,k,j=u
 return ((a+d)%3,(b+k)%3,(c+j+a*k)%3)
def coset(g,s):return tuple(sorted([g,mul(g,s),mul(g,mul(s,s))]))
O=[sorted({coset(g,s) for g in F}) for s in [x,y]]
V=[(0,g) for g in F]+[(j+1,C) for j,ss in enumerate(O) for C in ss]
def move(g,p,t):
 assert t==0
 k,v=p
 return (k,mul(g,v)) if k==0 else (k,tuple(sorted(mul(g,u) for u in v)))
perms=[tuple(V.index(move(g,v,0)) for v in V) for g in F]
def mask(A):return sum(1<<i for i in A)
def pts(A):
 while A:
  k=A&-A; yield k.bit_length()-1; A-=k
def dev(A,p):return mask(p[i] for i in pts(A))
def orb(A):return tuple(sorted({dev(A,p) for p in perms}))
def cycles(p):
 unseen=set(range(45)); out=[]
 while unseen:
  i=min(unseen); j=i; S=[]
  while j in unseen:
   unseen.remove(j); S.append(j); j=p[j]
  assert j==i
  out.append(tuple(sorted(S)))
 return sorted(out)
def sym(g):
 C=cycles(perms[F.index(g)])
 fix=tuple(u[0] for u in C if len(u)==1)
 assert len(fix) in (0,3)
 ans=sorted([u for u in C if len(u)==3]+([fix] if fix else []))
 assert len(ans)==15 and sorted(u for c in ans for u in c)==list(range(45))
 return ans
H=sym(h)
def coord(v):
 k,p=v
 if not k:return(k,p[0],p[1])
 if k==1:return(k,p[0][1])
 return(k,p[0][0])
index={coord(V[c[0]]):mask(c) for c in H}
D=((1,0),(0,1),(1,1),(1,2))
def skeleton(dX,dY):
 R=[[(1,b) for b in range(3)],[(2,a) for a in range(3)]]
 for a,b in product(range(3),repeat=2):
  R.append([(1,b),(2,a),(0,a,b)])
  for j,d in enumerate([dX,dY],1):
   x,y=(a+d[0])%3,(b+d[1])%3
   z=-(b+y)%3 if j==1 else -(a+x)%3
   R.append([(j,z),(0,a,b),(0,x,y)])
 for x,y in D:
  if (x,y) in (dX,dY):continue
  new={tuple(sorted((0,(a+t*x)%3,(b+t*y)%3) for t in range(3))) for a,b in product(range(3),repeat=2)}
  assert len(new)==3
  R+=list(new)
 assert len(R)==35 and len(Counter(tuple(sorted(e)) for T in R for e in combinations(T,2)))==105
 ans={sum(index[v] for v in T) for T in R}
 assert all({dev(A,p) for A in ans}==ans for p in perms)
 return ans
IDs=[[1,0],[1,2],[1,3],[2,0],[2,3],[3,0],[3,2]]
pool=[37595,43253,2894374,2901523,2941316,2969794,2984240,3048552,19173961,19179618,19179660,19179793,19468962,19546772,942151689,942154276,942162962,942679073,956629761,9797931666,9797931812,9817030802,9836316672,9874440265,9912713216,9934767176,9935324240,9937422480,9950007314,9950991426,9957282562,9969870980,9974063876,9999794185,10203218180,10203729988,10217597064,10218379336,10225846282,10238362129,10242621970,481036374820,481036380426,481036387426,481036387468,481055473956,490834306048,490853367808,492332646400,492380356608,494226374656,494261239808,5016524965908,5016526262817,5016539170050,5016547041544,5016556537924,5016622629056,5017465524256,5017528467584,5024038257153,5024038519810,5076653457424,5076659740680,5085245808769,5085250068610,5085254057987,5085258598664,5085276963348,5085279093265,5085310518308,5095442096256,5095508935712,5104703901760,5104711368706,5124165472320,5124166549508,5124197974544,5222682723424,5222684821664,5222692817792,5222697570314,5222714908692,5222715892804,5222749455425,5222751553665,5232612737056,5232620733184,5232679469057,5242545012744,5242545569808,5242552845056,5261470269456,5261485936642,5261502717956]
rows=[[0,1,2,3,11,12,14,17,18,20,21,24,25,28,32,35,36,40,42,43,45,46,48,51,52,54,57,58,60,63,65,67,69,72,73,76,79,81,83,88,91,92],[0,1,6,7,9,12,14,15,16,20,21,24,26,30,31,35,36,40,42,43,45,46,48,51,53,55,56,59,61,62,65,67,69,72,73,76,80,81,84,86,90,94],[0,1,4,5,9,13,14,15,16,20,21,24,27,29,33,35,38,39,42,43,45,46,48,51,53,55,56,59,61,62,66,67,70,71,73,77,78,82,85,87,89,93],[2,3,6,7,8,10,14,17,18,19,22,23,26,30,31,34,37,40,41,42,44,47,49,50,52,54,57,58,60,63,64,67,68,72,74,75,80,81,84,86,90,94],[4,5,6,7,8,9,14,15,16,19,22,23,26,30,31,35,38,39,41,42,44,47,49,50,53,55,56,59,61,62,66,67,70,71,73,77,80,81,84,86,90,94],[2,3,4,5,8,11,14,17,18,19,22,23,25,28,32,35,38,39,41,42,44,47,49,50,52,54,57,58,60,63,66,67,70,71,73,77,79,81,83,88,91,92],[4,5,6,7,8,9,14,15,16,19,22,23,26,30,31,35,38,39,41,42,44,47,49,50,53,55,56,59,61,62,66,67,70,71,73,77,80,81,84,86,90,94]]

assert len(V)==45 and len(set(perms))==27
assert all(tuple(p[j] for j in q) in perms for p in perms for q in perms)
allS=set()
subgroups=set()
for g,p in zip(F,perms):
 if g==e: continue
 subgroups.add(tuple(sorted((e,g,mul(g,g)))))
 C=[mask(c) for c in sym(g)]
 allS.update(a|b for a,b in combinations(C,2))
assert len(subgroups)==13
assert len(allS)==1347
ors={min(orb(A)) for A in allS}
assert len(ors)==151 and Counter(map(lambda A:len(orb(A)),ors))=={9:149,3:2}
expected=Counter({(3,3,3):117,(6,0,3):117,(6,3,0):117,(9,0,0):60,(0,9,0):1,(0,0,9):1})
assert IDs==[[i,j] for i,j in product(range(4),repeat=2) if i!=0 and j!=1 and i!=j]
for (i,j),selection in zip(IDs,rows):
 initial=skeleton(D[i],D[j])
 parts=[set(orb(pool[k])) for k in selection]
 assert len(initial)==35 and len(parts)==42 and all(len(z)==9 for z in parts)
 B=set().union(initial,*parts)
 assert len(B)==413 and all(b.bit_count()==9 for b in B)
 assert all((a&b).bit_count()<=5 for a,b in combinations(B,2))
 counts=Counter(mask(s) for b in B for s in combinations(pts(b),6))
 assert len(counts)==34692 and set(counts.values())=={1}
 assert all(counts[t]==1 for t in allS)
 hist=Counter(tuple(sum(V[u][0]==k for u in pts(t)) for k in range(3)) for t in B)
 assert hist==expected
 initS={mask(s) for b in initial for s in combinations(pts(b),6)}
 uncovered=allS-initS
 assert len(uncovered)==1134
 assert len({min(orb(t)) for t in uncovered})==126
 print((i,j),len(initial),len(B),len(counts),len(allS),len(uncovered),sorted(hist.items()))
print('verified seven literal simultaneous partial designs')
