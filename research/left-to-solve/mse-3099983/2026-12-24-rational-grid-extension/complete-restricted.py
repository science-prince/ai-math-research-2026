import sys, json, math, itertools, functools, hashlib, collections, time
from fractions import Fraction as Q
def isq(n): return n>=0 and math.isqrt(n)**2==n
def qisq(q): return isq(q.numerator) and isq(q.denominator)
def canon(A,B):
    D=math.lcm(*(Q(x).denominator for x in (*A,*B)))
    A,B=tuple(sorted(int(Q(x)*D*D) for x in A)),tuple(sorted(int(Q(x)*D*D) for x in B))
    assert all(isq(a+b) for a in A for b in B)
    z=math.gcd(*(math.isqrt(a+b) for a in A for b in B))**2
    a,b=A[0],B[0]
    AA=tuple((x-a)//z for x in A); BB=tuple((x+a)//z for x in B)
    CC=tuple((x-b)//z for x in B); DD=tuple((x+b)//z for x in A)
    assert all(isq(x+y) for x in AA for y in BB)
    return min((AA,BB),(CC,DD))
def cores(A,B):
    good = {a: {b for b in B if qisq(Q(a)+b)} for a in A}
    for R in itertools.combinations(sorted(good),4):
        P=set.intersection(*(good[a] for a in R))
        for S in itertools.combinations(sorted(P),4):yield canon(R,S)
@functools.cache
def fact(x):
    assert x>0
    fs={}
    p=2
    while p*p<=x:
        if x%p==0:
            e=0
            while x%p==0:x//=p;e+=1
            fs[p]=e
        p=(3 if p==2 else p+2)
    if x>1:fs[x]=1
    return fs
def dsieve(f,cap):
    d=[1]
    for p,e in f.items():
        a=[]
        for t in d:
            for _ in range(e+1):
                if t>cap:break
                a.append(t)
                t*=p
        d=a
    return d
def merge_sq(f,g):
    return {**f,**{p:f.get(p,0)+2*e for p,e in g.items()}}
def fsize(f):return math.prod(e+1 for e in f.values())
@functools.cache
def gapfact(u,v):
    f=dict(fact(v-u))
    for p,e in fact(v+u).items():f[p]=f.get(p,0)+e
    return f

def dsieveRestricted(f,df,cap):
    d=[1]
    for p,e in f.items():
        if p in df:
            if p==2:
                if e<3:return []
                opts=(p,p**(e-1))
            else: opts=(1,p**e)
        else:
            opts=(p**i for i in range(e+1))
        d=[a*t for t in opts for a in d if a*t<=cap]
        if not d:break
    return d

@functools.cache
def eligible(S,D,offset):
    # Different anchor from the original enumerator: extreme roots give its pair.
    x,y=S[0],S[-1]
    u,v=math.isqrt(x+offset),math.isqrt(y+offset)
    assert u*u==x+offset and v*v==y+offset
    gap=y-x
    f=gapfact(u,v)
    assert math.prod(p**e for p,e in f.items())==gap
    found=set(); visits=0; pair=0
    others=tuple(s-x for s in S)
    for dd in range(1,D+1):
        ss=dd*dd; N=gap*ss
        fd=fact(dd)
        for u0 in dsieveRestricted(merge_sq(f,fd),fd,math.isqrt(N)):
            visits+=1
            v0=N//u0
            if (v0-u0)&1: continue
            r=(v0-u0)//2
            if math.gcd(r,dd)!=1: continue
            pair+=1
            rr=r*r
            if all(isq(rr+ss*s) for s in reversed(others)):
                found.add(Q(rr,ss)-x)
    return tuple(sorted(found)),visits,pair
def grid_size(A,B):
    return sum(qisq(a+b) for a in A for b in B)
def pack(a):return [[x.numerator,x.denominator] for x in a]
def main(seeds,D,rounds,cap):
    todo=set(); rejected=[]
    for name,a,b in seeds:
        cc=set(cores(a,b))
        if not cc:rejected.append(name)
        todo.update(cc)
    print(json.dumps({'seed_rows':len(seeds),'initial_cores':len(todo),'rejected_seeds':rejected}),flush=True)
    seen=set(); found=set(); near={}; patterns=collections.Counter(); digests=[]; evidence=[]
    for r in range(rounds):
        new=set(); nh=0; delta=[0,0,0]; cases=[]; tick=time.monotonic()
        for (A,B) in sorted(todo):
            if len(seen)>=cap:break
            seen.add((A,B))
            RA,visA,pairA=eligible(B,D,A[0]); RB,visB,pairB=eligible(A,D,B[0])
            assert set(A)<=set(RA) and set(B)<=set(RB)
            a=tuple(sorted(set(RA)-set(A))); b=tuple(sorted(set(RB)-set(B)))
            patterns[(len(a),len(b))]+=1
            assert all(grid_size(A,(y,))==4 for y in b)
            assert all(grid_size((x,),B)==4 for x in a)
            delta[0]+=visA+visB;delta[1]+=pairA+pairB;delta[2]+=len(a)*len(b)
            for x,y in itertools.product(a,b):
                RR=tuple(sorted((*A,x)));SS=tuple(sorted((*B,y)))
                if qisq(x+y):
                    witness=canon(RR,SS)
                    found.add(witness);print(json.dumps({'FULL':witness}),flush=True)
                else:
                    assert grid_size(RR,SS)==24
                    d=math.lcm(*(Q(z).denominator for z in (*RR,*SS)))**2
                    aa=tuple(int(Q(z)*d) for z in RR); bb=tuple(int(Q(z)*d) for z in SS)
                    norm=math.gcd(*(math.isqrt(e+f) for e in aa for f in bb if isq(e+f)))**2
                    n1=(tuple((e-aa[0])//norm for e in aa), tuple((f+aa[0])//norm for f in bb))
                    n2=(tuple((f-bb[0])//norm for f in bb), tuple((e+bb[0])//norm for e in aa))
                    key=min(n1,n2)
                    assert grid_size(*(tuple(Q(i) for i in S) for S in key))==24
                    if key not in near:near[key]=(None if r else [A,B],pack((x,y)),r)
                    nh+=1
            if a or b:
                if not (set(A)<=set(RA) and set(B)<=set(RB)):raise ValueError
                new.update(cores(RA,RB))
            cases.append([A,B,pack(RA),pack(RB)])
        dg=hashlib.sha256(json.dumps(cases,separators=(',',':')).encode()).hexdigest()
        digests.append(dg);evidence.extend(cases)
        print(json.dumps({'round':r,'processed':len(cases),'prev_todo':len(todo),'new':len(new-seen),'visits':delta,'near_appearances':nh,'digest':dg,'seconds':round(time.monotonic()-tick,3)},sort_keys=True),flush=True)
        todo=new-seen
        if len(seen)>=cap or not todo or found:break
    print(json.dumps({'scale':D,'tested_cores':len(seen), 'remaining_cores':len(todo),'five_grid':len(found),'near_boards':[{'norm':k,'origin':v} for k,v in sorted(near.items())], 'extend_profile':sorted([[*k,v] for k,v in patterns.items()]),'cache':list(eligible.cache_info()),'digests':digests},sort_keys=True),flush=True)

if __name__=='__main__':
    from pathlib import Path
    here = Path(__file__).resolve().parent
    spec = json.loads((here/'seeds.json').read_text())
    seeds = [(n,[x*x-A[0]**2 for x in A],[y*y for y in B]) if mode=='compact' else (n,A,B) for n,A,B,mode in spec]
    if len(sys.argv)>4 and sys.argv[4]=='targeted':
        seeds = [row for row in seeds if row[0].startswith('Oleg')]+[('third near',[0,370048000,1725026625,6329664000,26220547584],[129600,609892416,6638990400,17281731600,87637107600])]
    main(seeds,*map(int,sys.argv[1:4]))
