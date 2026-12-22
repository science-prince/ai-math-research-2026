"""Exact rational replay for MO-102017. No dependencies besides Python 3."""
from fractions import Fraction as F
from random import Random

def zero(n, m): return [[F(0) for _ in range(m)] for _ in range(n)]
def eye(n): return [[F(i == j) for j in range(n)] for i in range(n)]
def scale(a, x): return [[a * t for t in row] for row in x]
def add(a, b): return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]
def sub(a, b): return add(a, scale(-1, b))
def mul(a, b):
    out = zero(len(a), len(b[0]))
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(b[k]):
                    if y: out[i][j] += x * y
    return out
def colsum(a): return list(map(sum, zip(*a)))
def norm(a): return max(map(sum, zip(*[[abs(x) for x in r] for r in a])))
def hcat(a, b): return [x + y for x, y in zip(a,b)]
def block(a,b,c,d): return hcat(a,b) + hcat(c,d)
def cut(a, rows, cols): return [[a[i][j] for j in cols] for i in rows]
def diag(l): return [[l[i] if i == j else F(0) for j in range(len(l))] for i in range(len(l))]
def split(m):
    d=diag([m[i][i] for i in range(len(m))])
    return sub(m,d),d
def ispos(a): return all(x>=0 for row in a for x in row)
def solve(a, b):
    """Direct row-pivoted exact Gauss-Jordan, all RHS columns."""
    n = len(a)
    if n==0: return []
    u = [list(map(F, x + y)) for x,y in zip(a,b)]
    for k in range(n):
        p = next(i for i in range(k,n) if u[i][k])
        u[k],u[p] = u[p],u[k]
        t = u[k][k]
        u[k] = [x/t for x in u[k]]
        for i in range(n):
            if i != k and u[i][k]:
                q=u[i][k]
                u[i] = [x-q*y for x,y in zip(u[i],u[k])]
    assert [z[:n] for z in u] == eye(n)
    return [z[n:] for z in u]

def inv(a): return solve(a,eye(len(a)))
def normalized(m): return all(s==1 for s in colsum(m)) and ispos(m)

def find_classes(m):
    r,d = split(m)
    n=len(r)
    reach = [set([j]) for j in range(n)]
    for j in range(n):
        todo=[j]
        while todo:
            k=todo.pop()
            for i in range(n):
                if r[i][k] and i not in reach[j]:
                    reach[j].add(i); todo.append(i)
    cc=set()
    for j in range(n):
        c=frozenset(i for i in reach[j] if j in reach[i])
        if all(not d[i][i] and reach[i] == c for i in c):
            cc.add(tuple(sorted(c)))
    return sorted(cc)

def prepare(m0,m1,m2):
    assert all(map(normalized,(m0,m1,m2)))
    n = len(m0)
    i0 = eye(n)
    classes=find_classes(m0)
    m=len(classes)
    assert m>0
    im=eye(m)
    c=[j for cls in classes for j in cls]
    t=[j for j in range(n) if j not in c]
    r0,d0=split(m0)
    r1,d1=split(m1)
    r2,d2=split(m2)
    v,w = sub(r1,r0), sub(d1,d0)
    v2,w2 = sub(r2,r0), sub(d2,d0)
    l0=sub(i0,r0)
    E=zero(n,m)
    H=zero(m,n)
    U=zero(n,n)
    if t:
        u=mul(cut(d0,t,t),inv(cut(l0,t,t)))
        for i,j in enumerate(t):
            for k,l in enumerate(t): U[j][l] = u[i][k]
    for ai, cls in enumerate(classes):
        S=cut(l0,cls,cls)
        S[-1]=[F(1)]*len(cls)
        ev=solve(S,[[F(0)]]*(len(cls)-1)+[[F(1)]])
        for j,idx in enumerate(cls):
            assert ev[j][0]>0
            E[idx][ai]=ev[j][0]
            H[ai][idx]=F(1)
        if t:
            row=[[sum(r0[i][j] for i in cls) for j in t]]
            arr=mul(row,inv(cut(l0,t,t)))[0]
            for j,idx in enumerate(t): H[ai][idx]=arr[j]
    assert mul(l0,E)==zero(n,m) and mul(H,l0)==zero(m,n)
    assert mul(H,E)==im and mul(U,l0)==d0
    assert mul(U,E)==mul(d0,E)==zero(n,m)
    assert ispos(H) and ispos(U) and ispos(E)
    assert all(a+b==1 for a,b in zip(colsum(H),colsum(U)))
    ve=mul(v,E)
    G=scale(-1,mul(H,ve))
    B=add(mul(w,E),mul(U,ve))
    assert ispos(B) and colsum(B)==colsum(G)
    assert all(G[i][j]<=0 for i in range(m) for j in range(m) if i!=j)
    Gi=inv(G)
    assert ispos(Gi)
    NJ=2*max(1,norm(Gi))
    BU=norm(inv(add(l0,mul(E,H)))) # valid upper bound on ||K_U||
    BA=max(1,BU+(1+BU*(1+norm(v)))*NJ)
    c2=norm(v2)
    CA=1+norm(v)+c2
    CO=norm(v)+c2
    BO=max(1,norm(w))
    const=2*CO*BA+2*BO*BA*BA*CA
    return locals()

def exact_vector_checks(data, θ, σ, test_residual):
    n,m=data['n'],data['m']
    l0,r0,d0,v,w,v2,w2, E,H, U,G,B,i0,im = (data[k] for k in
        ('l0','r0','d0','v','w','v2','w2','E','H','U','G','B','i0','im'))
    BA,CA,err_const = (data[k] for k in ('BA','CA','const'))
    assert BA*CA*σ <= F(1,2)
    ε,δ=σ*θ,σ*(1-θ)
    re=add(r0,add(scale(ε,v),scale(ε*ε,v2)))
    de=add(d0,add(scale(ε,w),scale(ε*ε,w2)))
    le=sub(i0,scale(1-δ,re))
    vector=inv(le) # original unscaled direct solve
    y_direct=mul(de,vector)
    # A separate solve at size n+m, then derive its output without unscaling.
    rhs=i0+zero(m,n)
    Ae=block(le,scale(1/σ,mul(sub(le,l0),E)),H,zero(m,m))
    Oe=hcat(de,scale(1/σ,mul(sub(de,d0),E)))
    assert mul(Oe,solve(Ae,rhs))==y_direct
    assert ispos(y_direct) and norm(y_direct) <= 1
    if not δ: assert all(s==1 for s in colsum(y_direct))
    if test_residual:
        x=[[F((-1)**i*(i+1),n)] for i in range(n)]
        z=[[F(i-1,n)] for i in range(n)]
        out_err=sub(mul(y_direct,x),mul(de,z))
        r=sub(x,mul(le,z))
        assert out_err==mul(y_direct,r) and norm(out_err) <= norm(r)
    # Profile computed in the compressed Markov operator and separate linear algebra versions.
    J=add(scale(1-θ,im),scale(θ,G))
    ec=solve(J,H)
    Y0=add(U,scale(θ,mul(B,ec)))
    assert colsum(Y0)==[1-(1-θ)*a for a in colsum(ec)]
    assert ispos(Y0) and norm(Y0)<=1
    d1=sub(scale(1-θ,r0),scale(θ,v))
    d2=sub(scale(θ*(1-θ),v),scale(θ*θ,v2))
    A0=block(l0,mul(d1,E),H,zero(m,m))
    A0i=inv(A0)
    assert norm(A0i) <= BA
    O0=hcat(d0,scale(θ,mul(w,E)))
    C0=mul(A0i,rhs)
    assert mul(O0,C0)==Y0
    err=norm(sub(y_direct,Y0))
    assert err <= err_const*σ
    # Verify exact quadratic-path expansion: don't use a floating fit or unknown constants.
    A1=block(d1,mul(d2,E),zero(m,n),zero(m,m))
    O1=hcat(scale(θ,w),scale(θ*θ,mul(w2,E)))
    dy=mul(sub(O1,mul(mul(O0,A0i),A1)),C0)
    A2=scale(1/(σ*σ),sub(sub(Ae,A0),scale(σ,A1)))
    O2=scale(1/(σ*σ),sub(sub(Oe,O0),scale(σ,O1)))
    m0=norm(A0i); a2=norm(A2); p=norm(A1)+σ*a2
    assert m0*p*σ <= F(1,2)
    b2=m0*m0*(a2+2*m0*p*p)
    bound2=norm(O0)*b2+2*m0*m0*p*norm(O1)+2*m0*norm(O2)
    assert norm(sub(sub(y_direct,Y0),scale(σ,dy))) <= σ*σ*bound2
    return y_direct,Y0,bound2,err/σ

def rand_column(rng,n,active):
    u=[rng.randrange(1,7) if i in active else 0 for i in range(n)]
    return [F(x,sum(u)) for x in u]
def rand_fixture(rng,t,cs,chain):
    n=sum(cs)+t
    m0,m1,m2=zero(n,n),zero(n,n),zero(n,n)
    classes=[]; a=t
    for k in cs:
        classes.append(list(range(a,a+k))); a+=k
    for j in range(n):
        cix=next((i for i,c in enumerate(classes) if j in c), None)
        if j < t:
            p=rand_column(rng,n,set(range(n)))
            u=rand_column(rng,n,set(range(n)))
        else:
            c=classes[cix]
            p=rand_column(rng,n,set(c)-{j})
            if chain:
                if cix+1 < len(classes):
                    # no immediate kill; effective movement to a different dead class.
                    a1=classes[cix+1][0]
                else:
                    # last class leaks only via the pre-existing positive-hazard T block.
                    assert t
                    a1=0
                u=rand_column(rng,n,{a1,*[i for i in c if i != j]})
            else:
                u=rand_column(rng,n,set(range(n)))
        r=rand_column(rng,n,set(range(n)))
        for i in range(n): m0[i][j],m1[i][j],m2[i][j]=p[i],u[i],r[i]
    assert find_classes(m0)==list(map(tuple,classes))
    return m0,m1,m2

def running_diag():
    rng=Random(102017)
    checks=0
    for _ in range(240):
        q=F(rng.randrange(17),16)
        a,b=(F(rng.randrange(1,17),16) for _ in range(2))
        M=[[a,1-b],[1-a,b]]
        R,D=split(M)
        y=mul(D,inv(sub(eye(2),scale(q,R))))
        den=1-q*q*(1-a)*(1-b)
        assert y == [[a/den,a*q*(1-b)/den],[b*q*(1-a)/den,b/den]]
        vals=[1- (1-q)*(1-a)*(1+q*(1-b))/den,
              1- (1-q)*(1-b)*(1+q*(1-a))/den]
        assert colsum(y)==vals
        checks+=1
    return checks

def target_allocations(rng):
    checks=0
    for _ in range(24):
        m0,_,_=rand_fixture(rng,1,[2,3],False)
        data=prepare(m0,eye(6),m0)
        E,H,U=data['E'],data['H'],data['U']
        xs=[[F(rng.randrange(-10,11),9)] for _ in range(6)]
        a=mul(H,xs)
        y=[]
        for choose in [0,-1]:
            P=zero(6,2)
            for j,c in enumerate(data['classes']): P[c[choose]][j]=F(1)
            w=[sum(P[i][j]/E[i][j] for j in range(2) if E[i][j]) for i in range(6)]
            # Exact affine M_e for very small ε from the mass target.
            m1=add(mul(m0,sub(eye(6),diag(w))),diag(w))
            # m1 need not be stochastic at ε=1 and w can exceed one. Test at scale ε≤min_i 1/w_i.
            e=F(1,512)
            me=add(scale(1-e,m0),scale(e,m1))
            assert normalized(me)
            ve,we=(sub(x,y) for x,y in zip(split(m1),split(m0)))
            ff=add(mul(we,E),mul(U,mul(ve,E)))
            assert ff==P
            assert scale(-1,mul(H,mul(ve,E)))==eye(2)
            y.append(add(mul(U,xs),mul(P,a)))
        assert norm(sub(*y))==2*norm(a)
        checks+=2
    return checks

def main():
    rng=Random(12102017)
    max_ratio=F(0); matrices=0; exact=0; extrap=0; no_direct=0
    example=None
    thetas=[F(0),F(1,16),F(1,2),F(16,17),F(1)]
    for i in range(36):
        chain=i%4==0 or i%4==1
        spec=[2,2] if i==0 else ([2,2,3] if i%4==0 else [2,3] if i%4==1 else [2] if i%4==2 else [3,3])
        t=2 if i==0 else (1+rng.randrange(2) if chain else rng.randrange(3))
        o=rand_fixture(rng,t,spec,chain)
        data=prepare(*o); matrices+=1
        if chain:
            assert all(o[1][j][j]==0 for cl in data['classes'] for j in cl)
            no_direct+=1
        scales=[1/(16*data['BA']*data['CA']),1/(32*data['BA']*data['CA'])]
        row=[]
        for theta in thetas:
            y0,base,c0,error_ratio = exact_vector_checks(data,theta,scales[0],True)
            y1,base1,c1,error_ratio1 = exact_vector_checks(data,theta,scales[1],False)
            assert base==base1
            assert norm(sub(sub(scale(2,y1),y0),base)) <= scales[0]**2*c0+2*scales[1]**2*c1
            max_ratio=max(max_ratio,error_ratio,error_ratio1)
            exact+=2; extrap+=1
            if example is None and i==0: row.append((str(theta),[str(base[k][t]) for k in range(data['n'])],str(colsum(base)[t])))
        if i==0: example=row
    cycles=running_diag()
    targets=target_allocations(rng)
    print("exact baselines",matrices,"with no direct class kill",no_direct,
          "direct-vs-bordered matrices",exact,"crossover and derivative tests",exact,
          "extrapolation tests",extrap,"closed form cycle tests",cycles,"signed extremal allocations",targets)
    print("maximum exact ||Y−Y*||₁/σ among sampled matrices: %.9f" % float(max_ratio))
    print("representative initial class column and mass (theta=epsilon/(epsilon+delta)):",example)

if __name__=="__main__": main()
