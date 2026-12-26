from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb, prod
import sys
sys.set_int_max_str_digits(0)

def literal(n):
    a=[0]*(n+1); b=[0]*(n+1)
    for x in range(1<<n):
        y=((x<<1)&((1<<n)-1))|(x>>(n-1))
        e=(x&y).bit_count()
        a[e]+=1
        if not e: b[x.bit_count()]+=1
    return a,b

def polys(N):
    a,b=[2],[1,1]
    tab=[a,b]
    for n in range(2,N+1):
        c=[0]*(n+1)
        for i,x in enumerate(b): c[i]+=x; c[i+1]+=x
        for i,x in enumerate(a): c[i]+=x; c[i+1]-=x
        assert all(x>=0 for x in c)
        tab.append(c)
        a,b=b,c
    return tab

def core(N,r):
    if r==0:return 1
    if 2*r>N:return 0
    q,rem=divmod(N*comb(N-r-1,r-1),r)
    assert rem==0
    return q

def run(e,n):
    if e==n:return 1
    N=n-e
    if N<2:return 0
    t=sum(core(N,r)*comb(r+e-1,e) for r in range(1,N//2+1))
    q,rem=divmod(n*t,N)
    assert rem==0
    return q+(e==0)

def activity_walk(N):
    counts=[0]*(N+1)
    for initial in (0,1):
        d={(initial,initial):1}
        for _ in range(N-1):
            nd=Counter()
            for (last,r),v in d.items():
                nd[0,r]+=v
                if last==0:nd[1,r+1]+=v
            d=nd
        for (last,r),v in d.items():
            if not (last and initial):counts[r]+=v
    return counts

p=polys(180)
h=sha256()
literal_checks=0
for n in range(2,17):
    a,b=literal(n)
    assert a==p[n] and b==activity_walk(n)
    literal_checks+=1<<n
    h.update(repr((n,a,b)).encode())
runchecks=0
for n in range(2,181):
    a=[run(e,n) for e in range(n+1)]
    assert a==p[n] and sum(a)==1<<n
    b=activity_walk(n)
    assert b==[core(n,r) for r in range(n+1)] and sum(b)==a[0]
    h.update(repr((n,a,b)).encode())
    runchecks+=n+1
print('literal cycle words:',literal_checks,'; run/transfer coefficients:',runchecks,flush=True)

ideals=[0,1]; ideals_total=0; literal_supports=0
dedekind=[None,3,6,20,168,7581,7828354]
for n in range(1,7):
    half=1<<(n-1)
    nxt=(i|(j<<half) for i in ideals for j in ideals if j&i==j)
    if n<6:
        ideals=list(nxt)
        nxt=iter(ideals)
    N=1<<n
    masks=[sum(1<<x for x in range(N) if x>>j&1) for j in range(n)]
    powers=[[j**j*(m-j)**(m-j) for j in range(m+1)] for m in range(N+1)]
    @lru_cache(None)
    def score(m,v):
        return prod(powers[m][j] for j in v)
    best=[0]*(N+1)
    cnt=0
    for s in nxt:
        cnt+=1
        if s:
            m=s.bit_count()
            d=score(m,tuple(sorted((s&b).bit_count() for b in masks)))
            best[m]=max(best[m],d)
    assert cnt==dedekind[n]
    ideals_total+=cnt
    for m in range(1,N+1):
        s=(1<<m)-1
        assert best[m]==score(m,tuple(sorted((s&b).bit_count() for b in masks)))
    if n<=4:
        independent=[0]*(N+1)
        for s in range(1,1<<N):
            m=s.bit_count()
            d=prod(powers[m][(s&b).bit_count()] for b in masks)
            independent[m]=max(independent[m],d)
        assert best==independent
        literal_supports+=(1<<N)-1
    h.update(repr((n,best)).encode())
print('exact uniform objective: ideals',ideals_total, '; literal supports',literal_supports,flush=True)

rlo,rhi=F(22360679,10**7),F(22360680,10**7)
assert rlo*rlo<5<rhi*rhi
glo,ghi=(1+rlo)/2,(1+rhi)/2
alo,ahi=1/(ghi*ghi*rhi),1/(glo*glo*rlo)
f2lo,f2hi=2/(5*rhi*ghi)-ahi*ahi,2/(5*rlo*glo)-alo*alo
blo,bhi=(f2lo+alo)/2,(f2hi+ahi)/2
assert F(170,1000)<alo<ahi<F(171,1000)
assert F(126,1000)<blo<bhi<F(127,1000)
assert ahi+bhi<F(298,1000)
assert 4<glo**3 and ghi**10<128
print('rational α, β₂, total intervals:', [str(float(k)) for k in (alo,ahi,blo,bhi,alo+blo,ahi+bhi)])

# Decimal selects the integer numbers of hot bits and displays a log cost.
# Their entire rank sweep, moments and partitions use exact integers.
def plan(n,q,m0):
    with localcontext() as ctx:
        ctx.prec=65
        z=1/Decimal(q)
        root=((1-z)**2+4).sqrt()
        phi=(1+Decimal(5).sqrt())/2
        lam=(1+z+root)/2
        v1=(1+z).ln(); v2=(1+z*z).ln()
        t1=z/(1+z); t2=2*z*z/(1+z*z)
        g=lam.ln()-phi.ln(); d=z*(1+(z-1)/root)/(2*lam)
        det=v1*t2-v2*t1
        u,v=(g*t2-v2*d)/det,(v1*d-g*t1)/det
        k=m0.bit_length()-1
        r=max(0,round(n*u+(Decimal(m0).ln()-k*Decimal(2).ln())/v1))
        s=max(0,round(n*v))
        l=n-k-r-s
        assert l>=0
        return k,r,s,l

def rank_replay(a,q,k,r,s,l):
    n=k+r+s+l; W=n+1
    tgt=Counter()
    cs=[comb(s,j) for j in range(s+1)]
    for i in range(r+1):
        for j in range(s+1):
            tgt[i+2*j]+=(1<<k)*comb(r,i)*cs[j]
    target=sorted((e+W*j,c*comb(l,j)) for (e,c) in tgt.items() for j in range(l+1))
    assert sum(c for _,c in target)==sum(a)==1<<n
    e_list=[(e,c)for e,c in enumerate(a) if c]
    nrm=sum(c*q**(n-e) for e,c in e_list)
    j=0; k_rem=target[j][1]; dn=up=mn=0
    for e,c in e_list:
        gp=q**(n-e)
        while c:
            j_energy,_=target[j]; eat=min(c,k_rem); c-=eat; k_rem-=eat
            diff=(j_energy-e)*eat*gp
            if diff<0:dn-=diff
            else:up+=diff
            mn+=j_energy*eat*gp
            if not k_rem:
                j+=1
                if j<len(target):k_rem=target[j][1]
    assert j==len(target)
    max_e=target[-1][0]
    pdf=F(nrm,q**n)
    qdf=F(sum(c*q**(max_e-e)for e,c in target),q**max_e)
    assert qdf==(1<<k)*(1+F(1,q))**r*(1+F(1,q*q))**s*(1+F(1,q**W))**l
    mean_num=sum(e*c*q**(n-e) for e,c in e_list)
    assert mn-mean_num==up-dn
    with localcontext() as ctx:
        ctx.prec=28
        ratio=qdf/pdf
        logratio=(Decimal(ratio.numerator)/Decimal(ratio.denominator)).ln()
        cost=logratio+Decimal(up-dn)/Decimal(nrm)*Decimal(q).ln()
        assert cost>=0
    return up,dn,nrm,ratio,cost

qpol=polys(512)
fixtures=0
for n in (192,384,512):
    for q in (6,8,12,16):
        k,r,s,l=plan(n,q,qpol[n][0])
        up,dn,nrm,ratio,cost=rank_replay(qpol[n],q,k,r,s,l)
        h.update(repr((n,q,k,r,s,l,up,dn,nrm,ratio)).encode())
        fixtures+=1
print('exact finite two-weight rank couplings:',fixtures, '(decimal log display only)')

m0,m1=2,1
nearest_low=(F(1),0); nearest_high=(F(1),0)
phase_bins=[0]*32
for n in range(6001):
    if n>=20:
        b=1<<(m0.bit_length()-1)
        if m0>b:
            nearest_high=min(nearest_high,(F(m0-b,m0),n))
            nearest_low=min(nearest_low,(F(2*b-m0,2*b),n))
        phase_bins[((m0-b)*32)//b]+=1
    m0,m1=m1,m0+m1
assert min(phase_bins)>0
h.update(repr((nearest_low,nearest_high,phase_bins)).encode())
print('dyadic witnesses on both sides:',nearest_low[1],nearest_high[1],
      '; 32 integer mantissa bins:',phase_bins)
print('transcript SHA256:',h.hexdigest())
print('PASS')
