#!/usr/bin/env python3
"""Independent exact integer checks, not a proof of termination or a p-adic solver."""
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from random import Random

def vp(a,p):
    assert a
    if p==2: return (a & -a).bit_length()-1
    n=0
    while a%p==0:
        n+=1; a//=p
    return n

def literal(x,cap=5000):
    xs=[x]; es=[]
    while x>1 and len(es)<cap:
        n=3*x+1
        e=vp(n,2); x=n>>e
        es.append(e); xs.append(x)
    assert x==1
    return xs,es

def build(xs,es):
    s=[0,*accumulate(es)]
    p=[xs[0]]+[1<<v for v in s[:-2]]+[(1<<s[-2])-(1<<s[-1])]
    # Synthetic division from the original coefficients, not from the trajectory formula.
    q=[p[0]]
    for c in p[1:-1]:
        q.append(3*q[-1]+c)
    assert p[-1]==-3*q[-1]
    assert q==[x<<h for x,h in zip(xs[:-1],s[:-1])]
    return q

def hull(heights):
    nodes=[]
    for i,h in enumerate(heights):
        while len(nodes)>1:
            a,b=nodes[-2:]
            if (b[1]-a[1])*(i-b[0]) < (h-b[1])*(b[0]-a[0]): break
            nodes.pop()
        nodes.append((i,h))
    result=[]
    for (i,v),(j,w) in zip(nodes,nodes[1:]):
        slope=F(w-v,j-i); b=slope.denominator
        res=tuple(int(heights[i+t]==v+slope*t) for t in range(0,j-i+1,b))
        result.append((slope,j-i,res))
    return tuple(result)

def brute_hull(heights):
    # Independent exact supporting-line definition, no stack construction.
    d=len(heights)-1; found=[]
    for i,j in combinations(range(d+1),2):
        s=F(heights[j]-heights[i],j-i)
        errs=[y-heights[i]-s*(x-i) for x,y in enumerate(heights)]
        if min(errs)<0: continue
        z=[u for u,y in enumerate(errs) if not y]
        if z[0]!=i or z[-1]!=j: continue
        b=s.denominator
        found.append((s,j-i,tuple(int(i+t in z) for t in range(0,j-i+1,b))))
    return tuple(found)

def wanted(vals,bitmasks):
    hs=[0]; portrait=[]
    for (s,m),mask in zip(vals,bitmasks):
        a,b=s.numerator,s.denominator
        end=m*b
        assert mask[0]==mask[-1]==1 and len(mask)==m+1
        prev=hs[-1]
        for i in range(1,end+1):
            y=prev+(a*i+b-1)//b
            if i%b==0 and not mask[i//b]: y+=1
            hs.append(y)
        portrait.append((s,end,mask))
    es=tuple(b-a for a,b in zip(hs,hs[1:]))
    assert all(e>=1 for e in es)
    assert brute_hull(hs)==tuple(portrait)==hull(hs)
    return es,tuple(portrait)

cycles={}
def init(M):
    n=3**M;r=1; ex={}
    for e in range(2*3**(M-1)):
        assert r not in ex and r%3
        ex[r]=e;r=(2*r)%n
    assert r==1 and set(ex)=={i for i in range(n) if i%3}
    cycles[M]=ex

def witness(pref,rem,M):
    k=len(pref)+1;n=3**(k+M)
    s=[0,*accumulate(pref)]
    c=sum(3**(k-1-i)*(1<<v) for i,v in enumerate(s))
    residue=(c+3**k*rem)*pow(1<<s[-1],-1,n)%n
    assert residue%3==1
    em=cycles[k+M][residue]; assert em%2==0
    per=2*3**(k+M-1)
    for z in range(20):
        e=em+z*per
        if not e: continue
        num=(1<<(s[-1]+e))-c
        x,rr=divmod(num,3**k)
        assert rr==0 and x%3**M==rem%3**M
        # Direct backwards substitution at every vertex; then independent forward trace.
        v=1;rev=[1]
        for f in reversed((*pref,e)):
            v,res=divmod((v<<f)-1,3)
            assert not res and v%2
            rev.append(v)
        if min(rev[1:])>1:
            assert rev[-1]==x
            xs,es=literal(x)
            assert xs==rev[::-1] and es==[*pref,e]
            return xs,es
    raise AssertionError("did not find a large positive branch")

def verify_portrait(xs,es,q):
    hs=list(accumulate([0,*es[:-1]]))
    v2=[vp(c,2) for c in q]
    assert v2==hs
    p2=hull(v2)
    assert sum(edge[1] for edge in p2)==len(q)-1
    assert all(s>=1 and ell%s.denominator==0 and r[0]==r[-1]==1
               and (s>1 or min(r)==1) for s,ell,r in p2)
    t=vp(xs[0],3)
    v3=[vp(c,3) for c in q]
    assert v3==[t]+[0]*(len(q)-1)
    d=len(q)-1
    p3=hull(v3)
    want=[] if not d else (([(-t,1)] if t else [])+([(0,d-int(bool(t)))] if d>int(bool(t)) else []))
    assert [(s,ell) for s,ell,_ in p3]==want
    return p2

def escape_unit(pref,t,w,M):
    d=len(pref);n=3**M;s=[0,*accumulate(pref)]
    # Independently expand the affine map using the exact backwards-sum formula.
    ds=[sum(3**(i-1-j)*(1<<s[j]) for j in range(i)) for i in range(1,d+1)]
    A=sum(3**((t+1)*i)*pow(w,d-i,n) for i in range(d+1))%n
    B=sum(3**(t*i)*D*pow(w,d-i-1,n) for i,D in enumerate(ds))%n
    u=(-B*pow(A,-1,n))%n
    assert u%3
    return u

for k in range(1,10): init(k)
traces=steps=small_hulls=0
for x in range(3,20_000,2):
    xs,es=literal(x);q=build(xs,es);p2=verify_portrait(xs,es,q)
    traces+=1;steps+=len(es)
    if len(q)<=16:
        assert p2==brute_hull([vp(c,2) for c in q]);small_hulls+=1

# Every small single-side fit, all binary residual masks, a spanning sample of joint portraits.
alltypes=[]
for b in range(1,5):
    for a in range(b,4*b+1):
        slope=F(a,b)
        if slope.denominator!=b:continue
        for m in range(1,7//b+1):
            for bits in product((0,1),repeat=m-1):
                if slope==1 and not all(bits):continue
                alltypes.append(((slope,m),(1,*bits,1)))
profile_count=joint=0; short=set()
for v,mask in alltypes:
    es,p=wanted([v],[mask]);profile_count+=1
    if len(es)<=4:short.add((es,p))
rng=Random(271082)
for _ in range(2500):
    choice=sorted(rng.sample(alltypes,rng.randrange(2,5)),key=lambda x:x[0][0])
    vs,ms=zip(*choice)
    if len({s for s,_ in vs})<len(vs): continue
    es,p=wanted(vs,ms);joint+=1
    if len(es)<=4:short.add((es,p))

synth=escts=0
for pref,p in sorted(short):
    for t in range(4):
        for u in (1,2):
            xs,es=witness(pref,3**t*u,t+1);q=build(xs,es)
            assert vp(xs[0],3)==t and verify_portrait(xs,es,q)==p
            synth+=1
    for t,M in [(1,1),(1,2),(1,3),(2,1),(2,2)]:
        for w in range(1,3**M):
            if not w%3:continue
            u=escape_unit(pref,t,w,M)
            xs,es=witness(pref,3**t*u,t+M);q=build(xs,es)
            d=len(q)-1;n=3**M
            coeff=[q[0]//3**t,*[q[i]*3**(t*(i-1)) for i in range(1,d+1)]]
            assert q[0]%3**t==0 and verify_portrait(xs,es,q)==p
            assert sum(c*pow(w,d-i,n) for i,c in enumerate(coeff))%n==0
            assert sum((d-i)*c*pow(w,d-i-1,3) for i,c in enumerate(coeff[:-1]))%3
            escts+=1
for pref in [(3,1),(2,1)]:
    xs,es=witness(pref,1,1); print(f"witness prefix={pref}, t=0, xs={xs}, exponents={es}")
print(f"literal_traces={traces} exact_steps={steps} independent_short_hulls={small_hulls}")
print(f"unit_group_cycles={len(cycles)} distinct_unit_residues={sum(map(len,cycles.values()))}")
print(f"single_side_profiles={profile_count} joint_profiles={joint} short_profiles={len(short)}")
print(f"actual_stopped_joint_v2_v3_witnesses={synth} actual_prescribed_escape_residue_witnesses={escts}")
