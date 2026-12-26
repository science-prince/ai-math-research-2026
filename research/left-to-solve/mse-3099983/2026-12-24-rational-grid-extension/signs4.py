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
def eligible(S,D):
    _,gap,x,y,f=min((fsize(fact(y-x)),y-x,x,y,fact(y-x)) for x,y in itertools.combinations(S,2))
    assert y-x==gap
    found=set(); visits=0; pair=0
    diff=tuple(s-x for s in S)
    for dd in range(1,D+1):
        ss=dd*dd; N=gap*ss
        for u in dsieve(merge_sq(f,fact(dd)),math.isqrt(N)):
            visits+=1
            v=N//u
            if (v-u)%2: continue
            r=(v-u)//2
            if math.gcd(r,dd)!=1:continue
            pair+=1
            rr=r*r
            if all(isq(rr+ss*s) for s in diff):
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
            RA,visA,pairA=eligible(B,D); RB,visB,pairB=eligible(A,D)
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

from pathlib import Path
spec=json.loads((Path(__file__).resolve().parent/'seeds.json').read_text())
SEEDS=[(n,[x*x-A[0]**2 for x in A],[y*y for y in B]) if mode=='compact' else (n,A,B) for n,A,B,mode in spec]
perm=[]
for p in itertools.permutations(range(4)):
    sg=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
    z=sum(1<<((i-1)*3+(j-1)) for i,j in enumerate(p) if i and j)
    perm.append((p,sg,z))
def signs4(R):
    W=[0]*512
    for p,sg,z in perm:
        W[z]+=sg*math.prod(R[i][p[i]] for i in range(4))
    l=1
    while l<512:
        for i in range(0,512,l*2):
            for j in range(i,i+l):
                p,q=W[j],W[j+l];W[j],W[j+l]=p+q,p-q
        l*=2
    return W
coreset=set().union(*(set(cores(A,B)) for _,A,B in SEEDS))
hashlog=hashlib.sha256(); zpat=collections.Counter(); w=None
for A,B in sorted(coreset):
    R=[[math.isqrt(a+b) for b in B] for a in A]
    assert all(R[i][j]**2==A[i]+B[j] for i in range(4) for j in range(4))
    S=signs4(R)
    s0=S.count(0);zpat[s0]+=1
    hashlog.update(json.dumps([A,B,s0,min(S),max(S)],separators=(',',':')).encode()+b'\n')
    if s0 and w is None:
        mask=S.index(0)
        M=[[R[i][j]*((-1)**((mask>>((i-1)*3+(j-1)))&1) if i and j else 1) for j in range(4)]for i in range(4)]
        assert sum(sg*math.prod(M[i][p[i]] for i in range(4)) for p,sg,_ in perm)==0
        w=(A,B,mask,M)
print(json.dumps({'cores':len(coreset),'classMasks':len(coreset)*512,'hist':dict(zpat),'w':w,'digest':hashlog.hexdigest()},sort_keys=True),flush=True)
