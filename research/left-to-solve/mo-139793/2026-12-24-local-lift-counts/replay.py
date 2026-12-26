#!/usr/bin/env python3
"""Exact independent combinatorial replay for twisted Gaussian conjugacy counts."""
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256

I=[[(1,0)]]
U=[[(0,1)]]
S=[[(0,0),(1,0)],[(1,0),(0,0)]]
O=[[(0,0),(-1,0)],[(1,0),(0,0)]]
H=[[(-1,0),(-1,1)],[(1,-1),(0,-1)]]

def diag(blocks):
    n=sum(map(len,blocks))
    A=[[(0,0)]*n for _ in range(n)]
    j=0
    for B in blocks:
        for i,r in enumerate(B): A[j+i][j:j+len(B)]=r
        j+=len(B)
    return A

def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def bar(a):return a[0],-a[1]
def phi(q,n):return prod((Fraction(q**i-1,q**i) for i in range(1,n+1)),start=Fraction(1))

def rows(m):
    for c in range(m//2+1):
        for a in range(m-2*c+1):
            b=m-2*c-a
            yield ('+',a,b,c), diag([I]*a+[U]*b+[S]*c), a*a+b*b, phi(2,a)*phi(2,b)*phi(2,c)
    if not (m%2):
        for e in range(m//2+1):
            f=m//2-e
            yield ('-',e,f), diag([H]*e+[O]*f), 2*e*e, phi(4,e)*phi(2,f)

def expected(m,k,s,frac):
    ambient=2**(2*k*m*m)*phi(2,m)
    fix=2**(k*m*m+s)*frac
    full=ambient/fix
    image=full*Fraction(2**(1+bool(s)),2**k)
    assert full.denominator==image.denominator==1
    return int(full),int(image)

def linear_basis_tag(items):
    B={}
    K=[]
    for k,u in enumerate(items):
        tag=1<<k
        for p in sorted(B,reverse=True):
            if u>>p&1:
                v,t=B[p]
                u^=v;tag^=t
        if u:B[u.bit_length()-1]=(u,tag)
        else:K.append(tag)
    return B,K

def linear_comb(coeff,vals):
    t=0
    while coeff:
        x=coeff&-coeff;coeff-=x
        t^=vals[x.bit_length()-1]
    return t

def orbit_linear(A):
    n=len(A)
    # Integral columns of T(X)=K bar(X)-X K.
    cols=[]
    for i,j,t in product(range(n),range(n),range(2)):
        col=[]
        v=[(1,0),(0,1)][t]
        for r,c in product(range(n),repeat=2):
            l=mul(A[r][i],bar(v)) if c==j else (0,0)
            q=mul(v,A[j][c]) if r==i else (0,0)
            col.extend(sub(l,q))
        cols.append(col)
    bits=lambda v:sum((b&1)<<k for k,b in enumerate(v))
    basis,ker=linear_basis_tag([bits(c) for c in cols])
    def remainder(x):
        for q in sorted(basis,reverse=True):
            if x>>q&1:x^=basis[q][0]
        return x
    obs=[]
    for x in ker:
        y=[sum(cols[i][j] for i in range(2*n*n) if x>>i&1) for j in range(2*n*n)]
        assert all(v%2==0 for v in y)
        obs.append(remainder(bits([v//2 for v in y])))
    ob,sol=linear_basis_tag(obs)
    honest=[linear_comb(t,ker) for t in sol]
    assert len(honest)==n*n
    projected=[sum((((x>>(2*j))^(x>>(2*j+1)))&1)<<j for j in range(n*n)) for x in honest]
    proj=tuple(x for x,_ in linear_basis_tag(projected)[0].values())
    allimages=[0]
    for x in proj:allimages += [p^x for p in allimages]
    def test(p):
        m=(1<<n)-1
        return len(linear_basis_tag([(p>>(j*n))&m for j in range(n)])[0])==n
    nonzero=sum(map(test,allimages))
    tr=sum(1<<(2*(i*n+i)+1) for i in range(n))
    half_imag=any((tr&x).bit_count()%2 for x in ker)
    return n*n-len(basis),Fraction(nonzero,len(allimages)),half_imag,len(allimages),len(ob)

class Ring:
    def __init__(self,k):
        self.k=k
        self.q=k*k
        self.one=1
        self.zero=0
        self.units4=frozenset([1,k-1,k,(k-1)*k])
        gg=[(a,b) for b in range(k) for a in range(k)]
        self.encode=lambda z:z[0]%k+k*(z[1]%k)
        f=self.encode
        self.add=tuple(tuple(f(add(a,b)) for b in gg) for a in gg)
        self.sub=tuple(tuple(f(sub(a,b)) for b in gg) for a in gg)
        self.mul=tuple(tuple(f(mul(a,b)) for b in gg) for a in gg)
        self.neg=tuple(f((-a,-b)) for a,b in gg)
        self.bar=tuple(f(bar(a)) for a in gg)
        self.inv={}
        for j,row in enumerate(self.mul):
            if 1 in row:self.inv[j]=row.index(1)
    def dot(self,u,v,w,x):
        return self.add[self.mul[u][v]][self.mul[w][x]]
    def mm(self,g,h):
        a,b,c,d=g; r,s,t,u=h
        return self.dot(a,r,b,t),self.dot(a,s,b,u),self.dot(c,r,d,t),self.dot(c,s,d,u)
    def det(self,g):
        a,b,c,d=g
        return self.sub[self.mul[a][d]][self.mul[b][c]]
    def adj(self,g):
        a,b,c,d=g
        return d,self.neg[b],self.neg[c],a

summary=[]
image_visits=0
linear_cases=0
for m in range(1,5):
    allk=[0,0]
    for code,A,s,phi_fix in rows(m):
        f,pr,half,nr,ob=orbit_linear(A)
        assert (f,pr,half,ob)==(s,phi_fix,bool(s),s),(code,f,pr,half,ob)
        image_visits+=nr
        linear_cases+=1
        allk[code[0]=='-']+=expected(m,2,s,phi_fix)[1]
    summary.append((m,tuple(allk)))
assert summary==[(1,(4,0)),(2,(224,128)),(3,(373760,0)),(4,(5337382912,2649751552))]

print('rank-two modulus-four exhaustive parameterizations:')
R=Ring(4)
allgood=[set(),set()]
globalgood=[set(),set()]
norm_all=[0,0]
norm_set=[set(),set()]
param=list(rows(2))
orbit_sets=[set() for _ in param]
lift_sets=[set() for _ in param]
for g in product(range(R.q),repeat=4):
    det=R.det(g)
    if det in R.inv:
        adj=R.adj(g)
        inv=tuple(R.mul[R.inv[det]][z] for z in adj)
        bg=tuple(R.bar[z] for z in g)
        for j,(_,A,_,_) in enumerate(param):
            K=tuple(R.encode(z) for r in A for z in r)
            v=R.mm(R.mm(inv,K),bg)
            orbit_sets[j].add(v)
            if det in R.units4:lift_sets[j].add(v)
    x=R.mm(g,tuple(R.bar[z] for z in g))
    for i,e in enumerate((1,3)):
        if x==(e,0,0,e):
            norm_all[i]+=1; norm_set[i].add(g)
for (code,A,s,fr),vs,ws in zip(param,orbit_sets,lift_sets):
    assert (len(vs),len(ws))==expected(2,2,s,fr),(code,len(vs),len(ws))
    sign=code[0]=='-'
    assert not (vs&allgood[sign]),code
    allgood[sign]|=vs;globalgood[sign]|=ws
    for g in vs:
        eps=R.k-1 if sign else 1
        assert R.mm(g,tuple(R.bar[z] for z in g))==(eps,0,0,eps)
    print(code,len(vs),len(ws))
print('all finite solutions',norm_all,'full K orbit unions',list(map(len,allgood)))
assert list(map(len,globalgood))==[224,128]
# Enumerate ALL genuine and non-genuine one-bit trials from every norm solution.
# The larger set is exhaustive: any lift must reduce to one of those solutions.
def literal_next(old,q):
    R=Ring(2*q)
    upper=tuple(product(range(4),repeat=4))
    embed=[(t%q+t//q*(2*q)) for t in range(q*q)]
    delta=[(t%2)*q+(t//2)*(2*q*q) for t in range(4)]
    new=[set(),set()]
    parents=[set(),set()]
    for sign,states in enumerate(old):
        eps=2*q-1 if sign else 1
        for g in states:
            a0,b0,c0,d0=(embed[z] for z in g)
            for i,j,k,l in upper:
                a,b,c,d=a0+delta[i],b0+delta[j],c0+delta[k],d0+delta[l]
                aa,bb,cc,dd=R.bar[a],R.bar[b],R.bar[c],R.bar[d]
                if R.dot(a,aa,b,cc)!=eps or R.dot(a,bb,b,dd)!=0:continue
                if R.dot(c,aa,d,cc)!=0 or R.dot(c,bb,d,dd)!=eps:continue
                new[sign].add((a,b,c,d))
                parents[sign].add(g)
    return new,parents

def exact_all_at_m2(r):
    out=[0,0]
    for code,A,s,frac in rows(2):
        out[code[0]=='-'] += 2**(4*r)*phi(2,2)/frac
    return list(map(int,out))

new8, parents4=literal_next(norm_set,4)
assert parents4==allgood
lit_counts=[norm_all,list(map(len,new8))]
assert lit_counts[-1]==exact_all_at_m2(3)==[17408,5120]
new16,parents8=literal_next(new8,8)
lit_counts.append(list(map(len,new16)))
assert lit_counts[-1]==exact_all_at_m2(4)==[278528,81920]
assert list(map(len,parents8)) == [sum(expected(2,3,s,fr)[0] for cod,_,s,fr in rows(2) if (cod[0]=='-')==bool(e)) for e in (0,1)]
for (code,_,s,_),vs in zip(param,orbit_sets):
    q=4
    # Count genuine versus spurious mod-8 lifts above this whole mod-4 type.
    def reduce(g):
        return tuple(z%q + (z//(2*q)%q)*q for z in g)
    sign=code[0]=='-'
    assert sum(reduce(g) in vs for g in new8[sign])==len(vs)*2**(4+s)
    assert sum(reduce(g) in vs for g in parents8[sign])==len(vs)*2**4
print('all finite norm solutions modulo four, eight, sixteen',lit_counts)
print('one-bit lifts from rank-two type proportions verified exactly')

# Independent modulus-2^k rank-one check for all units.
for k in range(2,7):
    q=2**k
    # Compute g^-1 bar(g) by (bar(g))^2/N(g), using odd integer inverses.
    real=set()
    imag=set()
    for a,b in product(range(q),repeat=2):
        if (a^b)&1:
            u=pow(a*a+b*b,-1,q)
            z=((a*a-b*b)*u%q,(-2*a*b)*u%q)
            real.add(z)
            imag.add((-z[1]%q,z[0]))
    assert len(real)==len(imag)==2**(k-1) and not (real&imag)
    assert set(real)&{(1,0),(q-1,0),(0,1),(0,q-1)}=={(1,0),(q-1,0)}
    assert set(imag)&{(1,0),(q-1,0),(0,1),(0,q-1)}=={(0,1),(0,q-1)}

# Odd primes: test exact full norm and determinant histograms from all 2x2 matrices.
for p in (3,5):
    R=Ring(p)
    split=p%4==1
    chi=1 if split else -1
    n=2
    cnt=(p**(n*(n-1)//2)*prod(p**i-1 for i in range(1,n+1))) if split else (p**(n*(n-1)//2)*prod(p**i+1 for i in range(1,n+1)))
    for eps in (1,p-1):
        target=(eps,0,0,eps);hist={}
        # First diagonal/upper off-diagonal fail quickly on most matrices.
        for g in product(range(R.q),repeat=4):
            a,b,c,d=g
            aa,bb,cc,dd=R.bar[a],R.bar[b],R.bar[c],R.bar[d]
            if R.dot(a,aa,b,cc)!=eps or R.dot(a,bb,b,dd)!=0:continue
            if R.dot(c,aa,d,cc)!=0 or R.dot(c,bb,d,dd)!=eps:continue
            t=R.det(g);hist[t]=hist.get(t,0)+1
        assert len(hist)==p-chi and set(hist.values())=={cnt//(p-chi)}
        assert R.units4.issubset(hist) and sum(hist.values())==cnt
        print('odd exhaustive',p,eps,'norm count',cnt,'det bins',len(hist),'global images',sum(hist[x] for x in R.units4))

print('linear cases',linear_cases,'invertibility mod 1+i visits',image_visits)
print('genuinely liftable modulo four, ranks 1..4:',summary)
print('summary SHA256',sha256(repr((summary,image_visits,linear_cases,lit_counts)).encode()).hexdigest())
print('PASS')
