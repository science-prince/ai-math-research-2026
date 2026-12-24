"""Exact independent replay for prescribed twin-bouquet path partitions."""
from collections import Counter
from itertools import product
from random import Random

def edge(a,b):
    assert a!=b
    return tuple(sorted((a,b)))

def expected(k,cyclic):
    links=list(zip(range(k-1),range(1,k)))
    if cyclic: links.append((k-1,0))
    return Counter(edge(2*a+u,2*b+v)
                   for a,b in links for u,v in product(range(2),repeat=2))

def edge_multiset(paths):
    assert all(len(P)>=2 and len(set(P))==len(P) for P in paths)
    return Counter(edge(a,b) for P in paths for a,b in zip(P,P[1:]))

def arm_routes(k):
    assert k>=2
    # The graph has k pairs. Store the two paths from the right end.
    L,H=[2,0],[2,1,3,0]
    for j in range(2,k):
        L,H=[2*j]+H,[2*j,2*j-1,2*j+1]+L
    r=2*(k-1)
    assert L[0]==H[0]==r and r+1 not in L and r+1 in H
    return r,r+1,L,H,[]

def cut_cycle(C,a,b):
    j=C.index(b)
    if C[(j-1)%len(C)]!=a:
        C=list(reversed(C))
        j=C.index(b)
    assert C[(j-1)%len(C)]==a
    return C[j:]+C[:j]

def cycle_routes(k):
    assert k>=3
    if k%2:
        r,b,L,H,_=arm_routes(k)
        assert 1 not in H
        return r,b,L,[r,0,b,1],[[1]+H]
    # Independent formulation: follow the two perfect-matching circuits.
    plain=[2*j+i for i in (0,1) for j in range(k)]
    alternating=[2*j+(i^(j%2)) for i in (0,1) for j in range(k)]
    r,b=1,0
    a,z=2*(k-1),2*(k-2)+1
    heavy=list(reversed(cut_cycle(plain,a,r)))
    if heavy[0]!=r:
        heavy.reverse()
    third=cut_cycle(alternating,z,a)
    return r,b,[r,a,z],heavy,[third]

def verify_local(k,cyclic):
    r,b,L,H,Z=(cycle_routes if cyclic else arm_routes)(k)
    assert L[0]==H[0]==r and b not in L and b in H
    assert expected(k,cyclic)==edge_multiset([L,H]+Z)
    return r,b,L,H,Z

def bouquet(parts):
    expect=Counter()
    L,H,Z=[],[],[]
    for i,(cyclic,k) in enumerate(parts,1):
        r,b,p,q,z=verify_local(k,cyclic)
        def f(v):
            return (0,0) if v==r else (0,1) if v==b else (i,v)
        L.append(list(map(f,p)))
        H.append(list(map(f,q)))
        Z.extend([list(map(f,P)) for P in z])
        expect.update({edge(f(a),f(b)):cnt for (a,b),cnt in expected(k,cyclic).items()})
    P=[a[::-1]+b[1:] for a,b in zip(L,H[1:]+H[:1])]+Z
    got=edge_multiset(P)
    assert got==expect and max(got.values())==1
    C=sum(flag for flag,_ in parts)
    R=len(parts)-C
    assert len(P)==2*C+R
    central=(0,0)
    assert sum(central in uv for uv in expect)==4*C+2*R==2*len(P)
    nbr={}
    for a,b in expect:
        nbr.setdefault(a,set()).add(b)
        nbr.setdefault(b,set()).add(a)
    assert len(nbr)==2*(1+sum(k-1 for _,k in parts))
    seen={central}
    Q=[central]
    while Q:
        for v in nbr[Q.pop()]-seen:
            seen.add(v)
            Q.append(v)
    assert seen==set(nbr)
    first_two=sorted(v for v in nbr if v[0]==1)
    j=first_two[0][1]//2
    ab=[v for v in first_two if v[1]//2==j]
    c=min(v for v in nbr if v[0]==2)
    assert len(ab)==2
    assert all(edge(u,v) not in expect for u,v in [(ab[0],ab[1]),(ab[0],c),(ab[1],c)])
    assert 2*C+R < len(nbr)//2
    return len(P),len(expect),len(nbr)

def main():
    local=0
    for flag,lo in [(False,2),(True,3)]:
        for k in range(lo,81):
            verify_local(k,flag)
            local+=1
    parts=[(False,k) for k in range(2,10)]+[(True,k) for k in range(3,10)]
    fixtures=[list(x) for x in product(parts,repeat=2)]+[list(x) for x in product(parts,repeat=3)]
    rng=Random(5831855)
    for _ in range(800):
        f=[bool(rng.getrandbits(1)) for _ in range(rng.randint(2,12))]
        fixtures.append([(flag,rng.randint(3 if flag else 2,40)) for flag in f])
    pp=ee=vv=0
    for F in fixtures:
        p,e,v=bouquet(F)
        pp+=p
        ee+=e
        vv+=v
    h3=sum(2*(1+sum(k-1 for _,k in F))>6 for F in fixtures)
    print("local arms and petals",local,"range up to 80 vertices before doubling")
    print("mixed bouquets",len(fixtures),"including H3-sized",h3)
    print("paths",pp,"graph edges verified",ee,"vertex total",vv)

if __name__=="__main__":
    main()
