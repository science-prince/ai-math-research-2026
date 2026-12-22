#!/usr/bin/env python3
"""Exact independent checks: shortest paths, brute grids, wedge maps."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random

def d(c, i, j):
    return max(0, c[i]-c[j])

def envelope(l,u,c):
    lo=[max(l[j]-d(c,j,i) for j in range(len(c))) for i in range(len(c))]
    hi=[min(u[j]+d(c,i,j) for j in range(len(c))) for i in range(len(c))]
    return lo,hi

def linear_envelope(l,u,c):
    n=len(c)
    low=[0]*n; high=[0]*n
    s=l[-1]-c[-1]
    for i in range(n-1,-1,-1):
        s=max(s,l[i]-c[i]);low[i]=max(l[i],c[i]+s)
    s=u[0]-c[0]
    for i in range(n):
        s=min(s,u[i]-c[i]);high[i]=min(u[i],c[i]+s)
    return low,high

def shortest(l,u,c,pins=()):
    """Difference constraints using only adjacent edges; no envelope calculations."""
    m=len(c); z=m
    a=[[None]*(m+1) for _ in range(m+1)]
    def edge(x,y,w):
        a[x][y]=w if a[x][y] is None else min(a[x][y],w)
    for k in range(m+1): edge(k,k,0)
    for k in range(m):
        edge(z,k,u[k]);edge(k,z,-l[k])
        if k:
            edge(k-1,k,c[k]-c[k-1])
            edge(k,k-1,0)
    for i,v in pins:
        edge(z,i,v); edge(i,z,-v)
    for k in range(m+1):
        for i in range(m+1):
            if a[i][k] is None: continue
            for j in range(m+1):
                if a[k][j] is None: continue
                edge(i,j,a[i][k]+a[k][j])
    return None if any(a[k][k]<0 for k in range(m+1)) else a

def witness(l,c,pins):
    return [max([l[i]]+[v-d(c,j,i) for j,v in pins]) for i in range(len(c))]

def valid(v,l,u,c):
    return (all(x<=y<=z for x,y,z in zip(l,v,u))
            and all(0<=v[i+1]-v[i]<=c[i+1]-c[i] for i in range(len(c)-1)))

def window_check(l,u,c):
    m=len(c)
    glo,ghi=envelope(l,u,c)
    assert linear_envelope(l,u,c)==(glo,ghi)
    p=shortest(l,u,c)
    ok = all(glo[i]<=u[i] for i in range(m))
    assert ok == (p is not None)
    assert ok == all(l[i]-u[j]<=d(c,i,j) for i in range(m) for j in range(m))
    if not ok: return None
    assert valid(glo,l,u,c) and valid(ghi,l,u,c)
    assert all(glo[i]==-p[i][m] and ghi[i]==p[m][i] for i in range(m))
    ans={}
    for a,b in combinations_with_replacement(range(m),2):
        dlo=max(0,glo[b]-ghi[a]);dhi=min(c[b]-c[a],ghi[b]-glo[a])
        assert dlo == -p[b][a] and dhi==p[a][b]
        for v,w in [(ghi[a],ghi[a]+dlo),(glo[a],glo[a]+dhi)]:
            f=witness(glo,c,[(a,v),(b,w)])
            assert valid(f,l,u,c) and f[a]==v and f[b]==w
        ans[a,b]=(dlo,dhi)
    return (glo,ghi,ans)

def rand_bounds(rng,n,S,construct):
    caps=[0]
    for _ in range(n-1): caps.append(caps[-1]+rng.randrange(0,S))
    if construct:
        f=[0]
        for i in range(1,n):
            f.append(f[-1]+rng.randrange(0,min(S-f[-1],caps[i]-caps[i-1])+1))
        l=sorted(rng.randrange(0,v+1) for v in f)
        u=sorted(rng.randrange(v,S+1) for v in f)
        assert valid(f,l,u,caps)
    else:
        l=sorted(rng.randrange(S+1) for i in range(n))
        u=sorted(rng.randrange(S+1) for i in range(n))
        u=[max(a,b) for a,b in zip(u,l)]
    den=rng.randrange(1,11)
    return ([Q(a,den) for a in l],[Q(a,den) for a in u],[Q(a,den) for a in caps])

def check_pins(l,u,c,glo,ghi,pins):
    ok=(all(glo[i]<=v<=ghi[i] for i,v in pins)
        and all(v-w<=d(c,i,j) for i,v in pins for j,w in pins))
    p=shortest(l,u,c,pins)
    assert ok==(p is not None)
    if ok:
        v=witness(glo,c,pins)
        assert valid(v,l,u,c) and all(v[i]==w for i,w in pins)

def upper_map(x,beta,a,b):
    left=a/beta
    if x<left: return beta*x
    if x>b: return x
    return a+(x-left)*(b-a)/(b-left)

def lower_map(x,beta,a,b):
    right=b/beta
    if right<=a:
        seam=(right+a)/2
        return x if x<seam else beta*x
    if x<=a: return x
    if x>=right: return beta*x
    return a+(x-a)*(b-a)/(right-a)

def cdf_23(x):
    return min(1,max(0,x-2))

def main():
    rng=Random(126549)
    feasible=0;windows=0;pins_checked=0
    for t in range(5000):
        n=rng.randrange(2,10)
        l,u,c=rand_bounds(rng,n,20,t%2==0)
        z=window_check(l,u,c)
        if z is None: continue
        feasible+=1
        glo,ghi,r=z
        windows+=len(r)
        for _ in range(4):
            pins=[]
            for j in range(rng.randrange(1,5)):
                i=rng.randrange(n)
                v=rng.choice([glo[i],ghi[i],(glo[i]+ghi[i])/2,Q(rng.randrange(-1,24),3)])
                pins.append((i,v))
            check_pins(l,u,c,glo,ghi,pins)
            pins_checked+=1
    print('difference-constraint instances=5000 feasible=',feasible,
          'window optima=',windows,'pin families=',pins_checked)

    brute_states=0;brute_cases=0
    for t in range(480):
        n=rng.randrange(2,6)
        l=sorted(rng.randrange(6) for _ in range(n))
        u=[max(a,b) for a,b in zip(l,sorted(rng.randrange(6) for _ in range(n)))]
        c=[0]
        for _ in range(1,n): c.append(c[-1]+rng.randrange(5))
        vv=[v for v in combinations_with_replacement(range(6),n) if valid(v,l,u,c)]
        brute_states+=len(vv)
        z=window_check(l,u,c)
        assert bool(z)==bool(vv)
        if vv:
            _,_,r=z
            for (a,b),bounds in r.items():
                vals=[v[b]-v[a] for v in vv]
                assert bounds==(min(vals),max(vals))
            brute_cases+=1
    print('brute grids=480 feasible=',brute_cases,'feasible paths=',brute_states)

    ratios=[]
    for _ in range(1300):
        n=rng.randrange(2,10)
        x=[0]
        for j in range(1,n): x.append(x[-1]+rng.randrange(1,8))
        l=sorted(rng.randrange(21) for _ in range(n))
        u=[max(a,b) for a,b in zip(l,sorted(rng.randrange(21) for _ in range(n)))]
        k=max([Q(0)]+[Q(l[i]-u[j],x[i]-x[j]) for j in range(n) for i in range(j+1,n)])
        assert shortest(l,u,[k*t for t in x]) is not None
        if k:
            r=k*Q(999,1000)
            assert shortest(l,u,[r*t for t in x]) is None
            ratios.append(k)
    print('minimum cap grids=1300, positive threshold=',len(ratios))

    n=0;gcases=0
    for beta in map(Q,['5/4','3/2','2','3','5']):
        for a in map(Q,['1/8','1/3','1','2','4']):
            for m in [Q(11,10),Q(6,5),Q(5,4),Q(3,2),Q(2),Q(3),Q(6)]:
                b=a*m
                points=sorted(set([Q(i,997)*b*3 for i in range(998)] +
                                  [a/beta,a,b,b/beta,(b/beta+a)/2]))
                for fun in [upper_map,lower_map]:
                    prev=None
                    for x in points:
                        y=fun(x,beta,a,b)
                        assert x<=y<=beta*x
                        if prev is not None: assert prev<y
                        prev=y
                        if fun==upper_map: assert (a<y<b)==(a/beta<x<b)
                        else: assert (a<y<b)==(a<x<b/beta)
                        n+=1
                    gcases+=1
    print('monotone transports=',gcases,'exact rational checks=',n)

    x=list(map(Q,[0,1,2,3,4,6,7]))
    l=[cdf_23(t/2) for t in x]; u=[cdf_23(t) for t in x]
    cap=[t/2 for t in x]
    lo,hi,r=window_check(l,u,cap)
    assert r[1,3]==(0,Q(1,2))
    assert min(cap[3]-cap[1],u[3]-l[1])==1
    assert shortest(l,u,[t/4 for t in x]) is not None
    assert shortest(l,u,[t*Q(249,1000) for t in x]) is None
    print('uniform [2,3], beta=2, K=1/2, interval [1,3], naive 1, exact',r[1,3],
          '; minimum feasible K=1/4')

if __name__=='__main__':main()
