#!/usr/bin/env python3
"""Independent literal replay: seven parts, no connected rainbow four-set."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

LABELS=range(7)
TRIPLES=tuple(combinations(LABELS,3))
PAIRS=tuple(combinations(LABELS,2))

def e(x,y): return (min(x,y),max(x,y))

def cp(U): return Q(7,8)+Q(9,8)*U, Q(5,6)-U/2
def scalar(U,D2): return Q(29,8)*U+Q(17,16)*U**2+U**3/48-(Q(25,12)+U/4)*D2

def branch_check(U,ds):
    M=max(ds); D2=sum(x*x for x in ds)
    c,p=cp(U); F=scalar(U,D2)
    W=(14-U)/4
    if U<=Q(1,2):
        assert F>=2*U/3 and p>0
        return 'low'
    if U>=3:
        assert F+p*W>0 and F-c*W/3>0
        return 'large'
    if M<Q(7,30)+3*U/10:
        assert F-c*W/3>0 and p>=-c/3
        return 'scatter'
    assert F-c*(2-M)/4+min(0,p)*W>0
    return 'one-part'

def scalar_checks():
    rng=Random(122167)
    n=Counter()
    for _ in range(4000):
        ds=[Q(rng.randrange(21),10) for i in LABELS]
        n[branch_check(sum(ds),ds)]+=1
    for top in range(201):
        for tail in range(13):
            ds=[Q(top,100)]+[Q(tail,100)]*6
            n[branch_check(sum(ds),ds)]+=1
    zmax=Q(23,60)
    tested=0
    for a in range(47):
        z=zmax*a/46
        for b in range(51):
            D=z+Q(b,100)
            f=(1-D/2)**2*(1+D/2)
            assert f>=1-Q(5,8)*D
            assert f-(Q(23,16)-Q(15,4)*z)*(Q(1,2)-D/12)>=Q(11,384)
            tested+=1
    print('Exact scalar branch evaluations:',sum(n.values()),dict(sorted(n.items())))
    print('Local low-cut triangle guards:',tested)

def cycle(d,labels):
    out=set(); m=2*d
    for i,j in zip(labels,labels[1:]+labels[:1]):
        out.update(e(i*m+d+x,j*m+y) for x in range(d) for y in range(d))
    return out

def dense_triangle(d):
    assert d%2==0
    m=2*d; a=d//2
    return {e(i*m+k*a+x,j*m+k*a+y)
            for i,j in combinations(range(3),2)
            for k in range(4) for x in range(a) for y in range(a)}

def random_components(d,blocks,rng):
    out=set(); m=2*d
    for B in blocks:
        candidates=[e(i*m+x,j*m+y) for i,j in combinations(B,2) for x,y in product(range(m),repeat=2)]
        rng.shuffle(candidates)
        deg=Counter()
        for x,y in candidates:
            if deg[x]<d and deg[y]<d and rng.random()<.57:
                deg[x]+=1; deg[y]+=1; out.add((x,y))
    return out

def double_rayed_hub(d):
    m=2*d
    # rungs sharing a leaf make a connected actual component across more than three parts,
    # but every rainbow connected component may contain just one hub vertex.
    return {e(i,j*m) for i in range(min(5,m)) for j in (i+1,i+2)}

def graph(d, E):
    m=2*d; n=7*m
    adj=[0]*n
    N=[[] for _ in range(n)]
    rays=[[0]*7 for _ in range(n)]
    ec=Counter()
    for x,y in E:
        i,j=x//m,y//m
        assert i<j
        adj[x]|=1<<y; adj[y]|=1<<x
        N[x].append(y); N[y].append(x)
        rays[x][j]+=1; rays[y][i]+=1; ec[i,j]+=1
    for v in range(n):
        assert len(N[v])<=d and sum(x>0 for x in rays[v])<=2
    for x,y in E:
        for a,b in product(N[x],N[y]):
            assert len({a//m,b//m,x//m,y//m})<4
    masks=[((1<<m)-1)<<(i*m) for i in LABELS]
    def tally(k):
        def go(J,bans):
            M=masks[J[0]] & ~bans
            if len(J)==1: return M.bit_count()
            ans=0
            while M:
                bit=M&-M; M-=bit
                ans+=go(J[1:],bans | adj[bit.bit_length()-1])
            return ans
        return sum(go(J,0) for J in combinations(LABELS,k))
    A5,A6=tally(5),tally(6)
    S=Q(A6,d**6)-Q(A5,4*d**5)
    mass={p:Q(ec[p],d*d) for p in PAIRS}
    ds=[2-sum(v for p,v in mass.items() if i in p) for i in LABELS]
    U=sum(ds); D2=sum(x*x for x in ds); c,p=cp(U)
    H=sum(a*max(0,a-1) for a in mass.values())
    ell=sum(a*max(0,1-a) for a in mass.values())
    K=0; g=0; t=0; X=0; r5=0; triweights={}
    paid=0
    for I in TRIPLES:
        z=sum(v for p,v in mass.items() if len(set(p)&set(I))==1)
        delta=sum(ds[i] for i in I)
        kappa=Q(1)
        for f in combinations(I,2): kappa*=mass[f]
        K+=kappa
        ti=0; gp=0
        for x,y,w in product(*(range(i*m,(i+1)*m) for i in I)):
            h=(adj[x]>>y&1)+(adj[x]>>w&1)+(adj[y]>>w&1)
            ti+=h==3
            gp+=h==2
        gi=Q(gp,d**3); ti=Q(ti,d**3)
        g+=gi; t+=ti
        triweights[I]=gi+2*ti
        outside=sum(v for pair,v in mass.items() if not set(pair).intersection(I))
        r5+=outside*triweights[I]
        X+=Q(15,8)*(U-delta+z)*(gi+2*ti)
        assert ti<=(2-(delta+z)/3)/4
        if U<=Q(1,2) and c>Q(15,4)*(U-delta+z) and ti:
            assert kappa>(c-Q(15,4)*(U-delta+z))*ti
            paid+=1
    def weighted_match(k):
        return sum(__import__('math').prod(mass[p] for p in B)
                   for B in combinations(PAIRS,k)
                   if len(set().union(*map(set,B)))==2*k)
    dp=weighted_match(2)-14; dq=weighted_match(3)-7
    j33=sum(a*b for (I,a),(J,b) in combinations(triweights.items(),2)
            if not set(I).intersection(J))
    assert S==30*U+26*(g+2*t)+Q(21,2)*dp-Q(15,4)*r5-dq+j33
    assert ell<=U+2*g+Q(9,2)*t
    assert g+3*t<=(14-U)/4
    bound=scalar(U,D2)+(Q(15,4)+U/4)*H+K+p*g-c*t+X
    assert S>=bound>=0,(d,E,S,bound,U,H,g,t)
    return S,g,t,A5,A6,branch_check(U,ds),paid

def main():
    scalar_checks()
    rng=Random(5837122)
    fixtures=[]
    for d in (1,2,3):
        fixtures.append((d,cycle(d,list(LABELS)),'equality'))
        fixtures.append((d,cycle(d,[0,1,2])|cycle(d,[3,4,5,6]),'split triangle contrast'))
        fixtures.append((d,cycle(d,[0,1,2,3,4,5]),'isolated part'))
        for i in range(12):
            labels=list(LABELS); rng.shuffle(labels)
            if i%2:
                E=cycle(d,labels)
                E=set(rng.sample(sorted(E),max(2,len(E)-i%(3*d+1))))
            else:
                E=random_components(d,[labels[:3],labels[3:6]],rng)
            fixtures.append((d,E,'random'))
    for d in (2,4):
        fixtures.append((d,dense_triangle(d)|cycle(d,[3,4,5,6]),'actual triangles at saturation'))
        fixtures.append((d,double_rayed_hub(d),'shared repeated hub color'))
    for d in (2,3):
        E=cycle(d,[0,1,2,3,4,5])
        for a in range(3):
            Q0=set(rng.sample(sorted(E),len(E)-a))
            fixtures.append((d,Q0,'one concentrated deficit'))
    n=Counter(); sums=[0,0]; tri=0; strict=0; paid=0
    for d,E,name in fixtures:
        S,g,t,A5,A6,b,z=graph(d,E)
        n[b]+=1
        sums[0]+=A5; sums[1]+=A6; tri+=t>0; strict+=S>0; paid+=z
        if name=='equality': assert S==0
        elif name!='random': assert S>0
        if name=='split triangle contrast': assert S==1 and t==0
        if name=='actual triangles at saturation': assert t==Q(1,2) and z>0
    print('Literal graphs:',len(fixtures),dict(sorted(n.items())),
          'strict',strict,'actual-triangle graphs',tri,'small-deficit label triangle payments',paid)
    print('Literal A5/A6 totals:',*sums)

if __name__=='__main__':
    main()
