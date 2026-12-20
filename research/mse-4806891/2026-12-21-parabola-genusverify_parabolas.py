from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from sympy import Poly,QQ,symbols
t=symbols('t'); V=list(product((0,1),repeat=2))
examples=[(Q(1,2),0,Q(1,2),13),(1,0,Q(-1,4),17),(2,-1,0,33),(1,1,0,41),(1,0,Q(1,3),49)]
def fact(a,b,c):
 f=a*t*t+b*t+c; labels={}; rows=[]
 for x,y in V:
  r=0
  for p,e in Poly((t-x)**2+(f-y)**2,t,domain=QQ).factor_list()[1]:
   if e%2:
    key=tuple(p.monic().all_coeffs()); labels.setdefault(key,(len(labels),p.degree())); r^=1<<labels[key][0]
  rows.append(r)
 piv={}
 for r in rows:
  while r and r.bit_length() in piv: r^=piv[r.bit_length()]
  if r: piv[r.bit_length()]=r
 return len(piv),sum(d for _,d in labels.values())
def predict(a,b,c):
 a,b,c=map(Q,(a,b,c)); f=lambda u:a*u*u+b*u+c; h=-b/(2*a)
 C={(x,y) for x,y in V if x==h and y==f(h)+1/(4*a)}; L={(x,y) for x,y in V if y==f(x)}
 def cross(P,R):
  x,y=P; X,Y=R; u,v=Q(x+X,2),Q(y-Y,2)
  return f(u)-a*v*v==Q(y+Y,2) and v*(2*a*u+b)==Q(X-x,2)
 K=[(P,R) for P,R in combinations(V,2) if cross(P,R)]; assert len(K)<=1 and len(C)<=1 and not C&L
 J=sum(not(C&set(pair)) for pair in K); k=4-len(C)
 assert (not J and len(L)<=1) if C else len(L)+J<=2
 return k,4*k-2*len(L)-2*J
def genus(k,B): return 1+2**(k-2)*(B-4)
def vp(x,p):
 n,d=x.numerator,x.denominator; v=0
 while n%p==0: n//=p; v+=1
 while d%p==0: d//=p; v-=1
 return v
hist=Counter(); grid=list(map(Q,('-2','-1','-1/2','0','1/2','1','2')))
for a,b,c in product(grid,repeat=3):
 if a:
  actual=fact(a,b,c); assert actual==predict(a,b,c); hist[genus(*actual)]+=1
interior_abscissae=[Q(1,2),Q(3,4),Q(3,4),Q(1,4),Q(1,2)]
for (a,b,c,g),x0 in zip(examples,interior_abscissae):
 assert 0<x0<1 and 0<a*x0*x0+b*x0+c<1
 actual=fact(a,b,c); assert actual==predict(a,b,c) and genus(*actual)==g
 for p in (2,3,5,7,11,13,17,19,23,29):
  T=Q(1,p**5)
  for x,y in V:
   q=((T-x)**2+(a*T*T+b*T+c-y)**2)/(a*T*T)**2
   assert q==1 or vp(q-1,p)>=(3 if p==2 else 1)
assert dict(hist)=={13:7,33:24,41:85,49:178}
print('294 grid factorizations:',dict(sorted(hist.items())))
print('Five genus examples, interior witnesses for the parabolas, and 200 local checks passed.')
