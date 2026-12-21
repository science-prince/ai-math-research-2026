from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

signs=list(product((-1,1),repeat=2))

def sqs(m):
    return {a*a%m for a in range(m)}

def qvals(m,x,y):
    return [((x-a)**2+(y-b)**2)%m for a,b in signs]

def residues(p):
    sq=sqs(p)
    inv4=pow(4,-1,p)
    out={s:[] for s in sq}
    for x,y in product(range(p),repeat=2):
        s=(x*x+y*y)*inv4%p
        if s not in sq:continue
        q=qvals(p,x,y)
        if all(j in sq for j in q):out[s].append((x,y,q.count(0)))
    return out

def projected_direct(m):
    sq=sqs(m)
    inv4=pow(4,-1,m)
    q1=[(x-1)**2%m for x in range(m)]
    q2=[(x+1)**2%m for x in range(m)]
    q0=[x*x%m for x in range(m)]
    out=set()
    for x in range(m):
        for y in range(m):
            s=(q0[x]+q0[y])*inv4%m
            if s not in sq or s in out:continue
            if all((q%m) in sq for q in
              (q1[x]+q1[y],q1[x]+q2[y],q2[x]+q1[y],q2[x]+q2[y])):
                out.add(s)
    return out

def split_targets(p,table):
    m=p*p
    i=next(a for a in range(m) if a*a%m==m-1)
    inv2=pow(2,-1,m)
    corners=[((a+i*b)*inv2%m,(a-i*b)*inv2%m) for a,b in signs]
    out=set()
    for x,y,nzero in sum(table.values(),[]):
        if nzero!=2:continue
        z=(x+i*y)*inv2%p
        w=(x-i*y)*inv2%p
        c=next(c for c in corners if c[0]%p==z)
        d=next(d for d in corners if d[1]%p==w)
        assert c!=d
        out.add((c[0]*d[1])%m)
    return out

expected={
5:{0:(0,0,0),1:(0,0,0),4:(0,0,4)},
7:{0:(1,0,0),1:(0,0,0),2:(0,0,0),4:(0,4,0)},
11:{0:(0,0,0),1:(0,0,0),3:(4,0,0),4:(0,0,0),5:(0,0,0),9:(0,0,0)},
13:{0:(0,0,0),1:(0,8,0),3:(0,0,0),4:(0,0,4),9:(0,0,0),
    10:(0,0,0),12:(0,0,0)}}

mods=(5,7,11,13,19,23,29,31,37,43,53)
tested=0
for p in mods:
    m=p*p
    tab=residues(p)
    counts={s:tuple(sum(z==j for _,_,z in pts) for j in range(3))
            for s,pts in sorted(tab.items())}
    assert all(sum(counts[s])==len(tab[s]) for s in tab)
    if p in expected:assert counts==expected[p]
    if p%4==3:
        allowed={s for s,pts in tab.items() if pts}
        targets=set()
        assert not any(counts[s][2] for s in tab)
    else:
        assert p%8==5
        allowed={s for s,pts in tab.items() if any(j<=1 for _,_,j in pts)}
        targets=split_targets(p,tab)
    predicted={s for s in sqs(m) if s%p in allowed or s in targets}
    assert projected_direct(m)==predicted
    if p==5:
        assert targets=={9}
        assert [r for r in range(m) if r*r%m in predicted]==[3,22]
    if p==13:
        assert targets=={134}
        assert {r for r in range(m) if r*r%m in predicted}=={
            r for r in range(m) if r%p in (1,12) or r in (50,119)}
    tested+=m*m
    print(p,'allowed unit-precision rows',len(allowed),'double targets',sorted(targets),
          'allowed squared-radius residues mod p²',len(predicted))
assert pow(48,-1,5)==2 and pow(48,-1,25)==12
print(tested,'total direct coordinate pairs; R=1/48 mod 5 succeeds, mod 25 fails.')

def lift_unit(p,n,prec=8):
    root=next(r for r in range(1,p) if r*r%p==n%p)
    mod=p
    for _ in range(1,prec):
        move=((n-root*root)//mod)*pow(2*root,-1,p)%p
        root+=mod*move
        mod*=p
    assert (root*root-n)%mod==0
    return root

def val(n,p,K):
    if not n:return K
    k=0
    while n%p==0:n//=p;k+=1
    return k

def rational_mod(q,m):
    return q.numerator*pow(q.denominator,-1,m)%m

def lift_double(p,R):
    K=8
    m=p**K
    s=rational_mod(R*R,m)
    i=lift_unit(p,-1)
    inv2=pow(2,-1,m)
    coords=[((a+i*b)*inv2%m,(a-i*b)*inv2%m) for a,b in signs]
    pair=next((z,u,Z,W) for z,u in coords for Z,W in coords
         if z*W%(p*p)==s%(p*p) and z!=Z)
    z0,w_first,z_other,w0=pair
    A=(w0-w_first)%m
    B=(z0-z_other)%m
    alpha=w0*pow(A,-1,m)%m
    assert alpha==z0*pow(B,-1,m)%m
    delta=(s-z0*w0)%m
    T=delta*pow(alpha,-1,m)%m
    assert T%(p*p)==0
    for U in range(1,p*p):
        if U%p==0:continue
        c=p*U
        d=((T//p)*pow(U,-1,m))%m
        aa=(c+d)*inv2%m
        bb=(c-d)*pow(2*i,-1,m)%m
        if val(aa,p,K)<3 and val(bb,p,K)<3:break
    else:assert False
    a=aa*pow(lift_unit(p,(1+bb*bb*pow(alpha*A*B,-1,m))%m),-1,m)%m
    z=(z0+a*a*pow(A,-1,m))%m
    w=(w0+bb*bb*pow(B,-1,m))%m
    assert s==z*w%m
    X=(z+w)%m
    Y=(z-w)*pow(i,-1,m)%m
    assert (X*X+Y*Y-4*s)%m==0
    ql=qvals(m,X,Y)
    v=[val(q,p,K) for q in ql]
    assert v.count(0)==2 and all(j in (0,2,4) for j in v)
    assert all((q//(p**j))%p in sqs(p)-{0} for q,j in zip(ql,v))
    return v

for p,R in ((5,Fraction(3)),(5,Fraction(22,26)),
            (13,Fraction(50)),(13,Fraction(119,170))):
    print('constructed double lift',p,str(R),lift_double(p,R))
