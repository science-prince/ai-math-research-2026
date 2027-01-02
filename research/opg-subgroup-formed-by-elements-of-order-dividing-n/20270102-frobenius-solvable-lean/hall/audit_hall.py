"""Exact element orders and explicit conjugate root-fiber sets."""
from math import gcd, lcm

def cyclic(n):
    return (n, lambda x,y:(x+y)%n)

def unit(p,n):
    return next(a for a in range(1,p) if pow(a,n,p)==1 and
                all(pow(a,d,p)!=1 for d in range(1,n) if n%d==0))

def affine(p,q,s):
    return (p*q,lambda u,v: p*((u//p+v//p)%q)+
        (u%p+pow(s,u//p,p)*(v%p))%p)

def gf8(a,b):
    x=0
    while b:
        if b&1:x^=a
        b//=2;a<<=1
        if a&8:a^=11
    return x

gp=[1]
for _ in range(6):gp.append(gf8(gp[-1],2))
assert sorted(gp)==list(range(1,8))

def qmul(x,y):
    u,v=x%4,y%4
    neg=(x>=4)^(y>=4)
    if u==0 or v==0:w=u|v
    elif u==v:w=0;neg=not neg
    else:w=u^v;neg^=((v-u)%3==2)
    return w+4*int(neg)

def qaut(k,x):
    return x//4*4+(1+(x%4+k-1)%3 if x%4 else 0)

def aaut(p,l,u,x):
    return x//p*p+pow(u,l,p)*(x%p)%p

cases=[
  ('C25:C4',cyclic(25),cyclic(4),lambda k,x:pow(7,k,25)*x%25),
  ('Q8:C3',(8,qmul),cyclic(3),qaut),
  ('C2^3:C7',(8,lambda a,b:a^b),cyclic(7),lambda k,x:gf8(gp[k],x)),
  ('AΓL1(8)',(8,lambda a,b:a^b),affine(7,3,2),
      lambda k,x:gf8(gp[k%7],x if k//7==0 else gf8(x,x) if k//7==1 else gf8(gf8(x,x),gf8(x,x)))),
  ('C2^7:C7',(128,lambda a,b:a^b),cyclic(7),lambda k,x:((x<<k)|(x>>(7-k)))&127),
]
for p,q,k in [(7,3,2),(13,3,4),(31,5,6),(7,2,3)]:
    a=unit(p,k)
    cases.append((f'(C{p}:C{q}):C{k}',affine(p,q,unit(p,q)),cyclic(k),
                  lambda l,x,p=p,a=a:aaut(p,l,a,x)))

def ords(n,mul):
    out=[]
    for x in range(n):
        y=x;k=1
        while y:
            y=mul(y,x);k+=1;assert k<=n
        out.append(k)
    return out

def audit(name,base,comp,aut):
    B,bmul=base;K,kmul=comp;N=B*K
    assert gcd(B,K)==1
    M=lambda x,y: B*kmul(x//B,y//B)+bmul(x%B,aut(x//B,y%B))
    order_g=ords(N,M)
    order_b=ords(B,bmul)
    order_k=ords(K,kmul)
    assert order_g[:B]==order_b
    inv=[next(y for y in range(B) if bmul(x,y)==0) for x in range(B)]
    fix=[]
    lift=[]
    for k in range(K):
        c=[x for x in range(B) if aut(k,x)==x]
        fix.append(c)
        lift.append({(bmul(bmul(b,h),aut(k,inv[b])),h) for h in c for b in range(B)})
    exact=positive=0;total=0;hits=0
    for n in range(1,N+1):
        if N%n:continue
        m=gcd(n,B);r=gcd(n,K)
        eligible=[k for k in range(K) if r%order_k[k]==0]
        root_b=[x for x in range(B) if m%order_b[x]==0]
        num=0;criterion=len(eligible)==r
        for k in range(K):
            actual={x for x in range(B) if n%order_g[B*k+x]==0}
            if k not in eligible:
                assert not actual
                continue
            C=fix[k]
            b=B//len(C)
            assert B%len(C)==0
            w={h for h in C if m%order_b[h]==0}
            via={x for x,h in lift[k] if h in w}
            assert actual==via and len(actual)==b*len(w)
            assert b*gcd(m,len(C))==m*gcd(b,B//m)
            assert len(actual)%m==0 and len(actual)>=m*gcd(b,B//m)
            criterion&=gcd(b,B//m)==1 and len(w)==gcd(m,len(C))
            num+=len(actual);hits+=1
            if len(actual)>m:positive+=1
        assert num>=n and (num==n)==criterion
        if num==n:
            exact+=1
            assert len(root_b)==m and len(eligible)==r
            assert all(n%order_g[B*k+x]==0 for k in eligible for x in root_b)
        total+=1
    print(name,'orders',B,K,'divisors',total,'fibres',hits,'strict',positive,'equal',exact)
    return N,total,hits,positive,exact
def audit_local(name,Giro,B,Qiro,mul,pi,qlift,qtimes):
    bn=len(B);assert gcd(bn,Qiro)>1
    oq=ords(Qiro,qtimes)
    og=ords(Giro,mul)
    tested=0; mixed=0
    for n in range(1,Giro+1):
        if Giro%n:continue
        m=gcd(n,bn)
        for k in range(Qiro):
            if n%oq[k]==0:
                nr=n
                while gcd(nr,bn)>1:nr//=gcd(nr,bn)
                np=n//nr
                cyc=[0]
                for i in range(1,oq[k]):cyc.append(qtimes(cyc[-1],k))
                best=[(u,v) for u in cyc for v in cyc
                      if np%oq[u]==0 and nr%oq[v]==0 and qtimes(u,v)==k]
                assert len(best)==1
                u0,v0=best[0];v=qlift(v0);assert pi(v)==v0 and og[v]==oq[v0]
                c=sum(mul(b,v)==mul(v,b) for b in B)
                z=sum(pi(x)==u0 and np%og[x]==0 and mul(x,v)==mul(v,x) for x in range(Giro))
                actual=sum(pi(x)==k and n%og[x]==0 for x in range(Giro))
                assert bn%c==0 and actual==bn//c*z
                mixed+=1
            if gcd(oq[k],bn)!=1:continue
            x=qlift(k)
            assert pi(x)==k and og[x]==oq[k]
            C=[b for b in B if mul(b,x)==mul(x,b)]
            if n%oq[k]==0:
                exact=sum(pi(y)==k and n%og[y]==0 for y in range(Giro))
                assert bn%len(C)==0
                assert exact==bn//len(C)*sum(m%og[b]==0 for b in C)
                tested+=1
            else:
                assert not any(pi(y)==k and n%og[y]==0 for y in range(Giro))
    print(name,'non-Hall local fibres',tested,'mixed centralizer compares',mixed)

if __name__=='__main__':
    a=[audit(*c) for c in cases]
    print('EXIT0 exhaustive conjugate-root sets and gap formula',tuple(map(sum,zip(*a))))
    audit_local('Q8:C6 quotient order 3',48,list(range(8)),6,
        lambda x,y:8*((x//8+y//8)%6)+qmul(x%8,qaut(x//8,y%8)),
        lambda x:x//8,lambda k:8*k,cyclic(6)[1])
    audit_local('globally nonsplit Q8×C3 over central C2',24,[0,4],12,
        lambda x,y:8*((x//8+y//8)%3)+qmul(x%8,y%8),
        lambda x:4*(x//8)+x%4,lambda k:8*(k//4)+k%4,
        lambda j,k:4*((j//4+k//4)%3)+((j%4)^(k%4)))
    print('EXIT0 coprime-element localization, including one nonsplit extension')
