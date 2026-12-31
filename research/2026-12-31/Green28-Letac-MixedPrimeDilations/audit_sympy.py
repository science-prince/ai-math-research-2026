import sympy as s, math, warnings
warnings.filterwarnings("ignore")
x=s.symbols("x")
P=x**5+x**4+x**2+1
Q=x**7+x**6+x**4+1
F=P.subs(x,x**2)*Q.subs(x,x**11)
def p(f,q):return s.Poly(f,x,modulus=q)
def row(f,q):
  return [(tuple(int(h.nth(i))%q for i in range(h.degree()+1)),e) for h,e in p(f,q).factor_list()[1]]
for q in (3,137,353):
 print(q,row(P,q),row(Q,q))
 if q!=3:
  H=p(F,q)
  print("sqfree",s.gcd(H,H.diff()).degree())
  allnorm=[((-1)**(len(h)-1)*h[0])%q for h,_ in row(P if q==137 else Q,q)]
  D=15 if q==137 else 20;t=2 if q==137 else 11
  print("norm",allnorm, "values",[pow(a,(q-1)//t,q) for a in allnorm],"D",D,"phase",pow(q,D,22))
print("negative",P.subs(x,-s.Rational(7,5)),Q.subs(x,-s.Rational(7,5)))
print("support",sorted(m[0] for m in s.Poly(F,x).monoms()))
H=x**103+1
assert s.Poly(F*H,x).degree()==190
assert all(a==1 for a in s.Poly(F*H,x).coeffs())
assert len(s.Poly(F*H,x).coeffs())==32
for q,k,D in ((137,2,15),(353,11,20)):
  f=p(F*H,q)
  assert s.gcd(f,f.diff()).degree()==0
  order=int(s.n_order(q,206))
  print("cyclotomic extension squarefree, order, D",q,order,math.lcm(order,D))
disc=abs(int(s.discriminant(s.expand(F),x)))
v=0
while disc%11==0: disc//=11; v+=1
assert v>=77
print("Disc v11 of product",v)

assert s.expand(F).subs(x,-1)==8
for q,D0,order in ((137,15,17),(353,20,102)):
    assert s.n_order(q,103)==order and order%17==0 and (22*D0)%17!=0
    assert pow(q,22*D0,103)!=1
print("infinite-family fixed prime/order checks passed")
F=P.subs(x,x**2)*Q.subs(x,x**7)
for q,k in ((137,2),(281,7)):
    rr=[s.Poly(G,x,modulus=q).factor_list()[1] for G in (P,Q)]
    groups=[[tuple(int(f.nth(j))%q for j in range(f.degree()+1)) for f,e in grp] for grp in rr]
    assert all(e==1 for G in rr for f,e in G)
    t=int(s.n_order(q,14))
    D=math.lcm(t,*(f.degree() for grp in rr for f,e in grp))
    assert (D,k) in ((15,2),(12,7))
    fq=s.Poly(F,x,modulus=q)
    assert s.gcd(fq,fq.diff()).degree()==0
    symbols=[pow(int(f.nth(0))*(-1)**f.degree(),(q-1)//k,q) for f,e in rr[k!=2]]
    print(q,groups,t,D,symbols)
print(sorted(i[0] for i in s.Poly(F,x).monoms()))
assert all(t==1 for t in s.Poly(F,x).coeffs())
