#!/usr/bin/env python3
"""Exact independent finite replay. No solver, packages or floating point."""
from collections import Counter, defaultdict
from itertools import combinations, product

def times8(a,b):
    r=0
    while b:
        if b&1:r^=a
        b//=2
        a*=2
        if a&8:a^=11
    return r

def field(q):
    return ((lambda a,b:(a+b)%q),(lambda a,b:a*b%q)) if q!=8 else ((lambda a,b:a^b),times8)

def line_tuple(q,l,x,y):
    add,mul=field(q)
    return x,y,add(x,y),add(x,mul(l,y))

def board(q,R):
    return frozenset((i//q,i%q) for i in range(q*q) if R>>i&1)

def mask(q,P):return sum(1<<(q*x+y) for x,y in P)

def check_board(q,l,R,h=4):
    assert len(R)==2*q
    P=list(product(range(q),repeat=2))
    add,mul=field(q)
    all_stats=Counter()
    slopes=[j for j in range(q)]
    for s in slopes+[q]:
        v=[sum((y if s==q else add(x,mul(s,y)))==z for x,y in R) for z in range(q)]
        all_stats[tuple(sorted(v))]+=1
    stats=[]
    for i in range(h):
        f=tuple(sum(line_tuple(q,l,x,y)[i]==z for x,y in R) for z in range(q))
        stats.append(tuple(sorted(f)))
        all_stats[tuple(sorted(f))]-=1
    assert +all_stats=={(2,)*q:q+1-h}
    return tuple(sorted(stats))

def stripe(q,l,i,a,b):
    return frozenset((x,y) for x,y in product(range(q),repeat=2) if line_tuple(q,l,x,y)[i] in (a,b))

def q7boards(l):
    stripe_boards={stripe(7,l,i,a,b) for i in range(4) for a,b in combinations(range(7),2)}
    normal=set()
    for j in range(1,7):
        co=((l-1)*j%7,l*(1-l)*j%7,-l*j%7,j)
        choices=[]
        for a in co:
            sums=[sum((a*z*z+c)%7 for z in range(7)) for c in range(7)]
            assert min(sums)==14 and sums.count(14)==2
            choices.append([c for c,s in enumerate(sums) if s==14])
        for cs in product(*choices):
            if sum(cs)%7!=6:continue
            ss={(x,y):sum((a*z*z+c)%7 for a,c,z in zip(co,cs,line_tuple(7,l,x,y)))
                for x,y in product(range(7),repeat=2)}
            if all(s in (6,13) for s in ss.values()):
                R=frozenset(p for p,s in ss.items() if s==13)
                assert R not in normal
                normal.add(R)
    all_quad={frozenset(((x+a)%7,(y+b)%7) for x,y in R)
              for R in normal for a,b in product(range(7),repeat=2)}
    assert len(normal)==12 and len(all_quad)==588 and len(stripe_boards)==84
    assert not stripe_boards&all_quad
    assert all(all(z!=(2,)*7 for z in check_board(7,l,R)) for R in all_quad)
    assert all(check_board(7,l,R).count((2,)*7)==3 for R in stripe_boards)
    return {stripe(7,l,i,0,1) for i in range(4)},normal

S=tuple(range(8))
def q8profiles():
    residues=[]
    for a in product((0,2,4,6),repeat=3):
      for b in product((0,4),repeat=3):
        pairs=((0,1),(0,2),(1,2))
        residues.append(tuple((sum(a[i] for i in range(3) if z>>i&1)+
              sum(b[i] for i,(j,k) in enumerate(pairs) if z>>j&1 and z>>k&1))%8 for z in S))
    assert len(set(residues))==512
    def lifts(f):
        a=sum(f)
        if a>16 or (16-a)%8:return ()
        return tuple(tuple(8 if i in z else f[i] for i in S) for z in
                     combinations([i for i in S if not f[i]],(16-a)//8))
    return {f:{c:l for c in S if (l:=lifts(tuple((x+c)%8 for x in f)))} for f in residues}

def q8boards(l,profiles):
    by_difference=defaultdict(list)
    for f,opts in profiles.items():
        if opts:by_difference[tuple((f[x^y]-f[x]-f[y])%8 for x,y in product(S,repeat=2))].append(f)
    masks=set()
    yc=[times8(l,y) for y in S]
    for g,gopts in profiles.items():
        if not gopts:continue
        k=tuple((-g[x^z]+g[x]+g[z])%8 for x in S for z in yc)
        for f in by_difference[k]:
            u=tuple((-f[x]-g[x])%8 for x in S)
            v=tuple((-f[y]-g[z])%8 for y,z in zip(S,yc))
            for ca,cb,cc in product(profiles[u],profiles[f],gopts):
              cd=(6-ca-cb-cc)%8
              for a,d,b,c in product(profiles[u][ca],profiles[v].get(cd,()),profiles[f][cb],gopts[cc]):
                vs=[a[x]+d[y]+b[x^y]+c[x^z] for x in S for y,z in zip(S,yc)]
                if all(z in (6,14) for z in vs):
                    R=sum(1<<i for i,z in enumerate(vs) if z==14)
                    assert R not in masks
                    masks.add(R)
    return {board(8,R) for R in masks}

def q8affine_orbits(l,bs):
    # Enumerate every invertible linear map preserving the missing point directions.
    M={(0,1),(1,0),(1,1),(l,1)}
    def direction(x,y):
        if not y:return 1,0
        return next(i for i in S if times8(i,y)==x),1
    def act(m,x,y):
        a,b,c,d=m
        return times8(a,x)^times8(b,y),times8(c,x)^times8(d,y)
    lm=[m for m in product(S,repeat=4) if times8(m[0],m[3])!=times8(m[1],m[2])
        and {direction(*act(m,*v)) for v in M}==M]
    assert len(lm)==28
    stamps=set(); reps=[]
    for R in sorted(bs,key=lambda R:mask(8,R)):
        if R in stamps:continue
        lmR={frozenset(act(m,*v) for v in R) for m in lm}
        orb={frozenset((x^a,y^b) for x,y in U) for U in lmR for a,b in product(S,repeat=2)}
        assert not (orb&stamps) and orb<=bs and len(orb)==112
        stamps |= orb
        reps.append(R)
    assert stamps==bs
    return reps,len(lm)

def extension_degrees(q,l,R,h=4):
    P=sorted(set(product(range(q),repeat=2))-R)
    n=len(P);k=q-2
    rows=[line_tuple(q,l,*p)[:h] for p in P]
    adj=[0]*n;en={}
    for i,r in enumerate(rows):
        for j,s in enumerate(rows[:i]):
            if any(a==b for a,b in zip(r,s)):
                adj[i]|=1<<j;adj[j]|=1<<i;en[j,i]=len(en)
    assert set(v.bit_count() for v in adj)=={n-1-(q+1-h)*(k-1)}
    blocks=[]; containing=[[] for _ in P]
    def enumerate_blocks(c,seq,vm):
        if len(seq)==k:
            em=sum(1<<en[i,j] for i,j in combinations(seq,2))
            for i in seq: containing[i].append((vm,em))
            blocks.append((vm,em))
            return
        while c.bit_count()>=k-len(seq):
            b=c&-c;c^=b;i=b.bit_length()-1
            enumerate_blocks(c&adj[i],seq+[i],vm|b)
    enumerate_blocks((1<<n)-1,[],0)

    # Algorithm X with a minimum-column branching choice.
    def partition(left,used):
        if not left:
            yield used;return
        cand=None;rem=left
        while rem:
            p=rem&-rem;rem^=p
            opts=[(m,e) for m,e in containing[p.bit_length()-1] if left&m==m]
            if not opts:return
            if cand is None or len(opts)<len(cand):cand=opts
        for m,e in cand: yield from partition(left^m,used|e)
    rounds=list(partition((1<<n)-1,0))
    assert len(rounds)==len(set(rounds))
    # Separately enumerate completed masks with a reverse-tie minimum-column
    # recursion carrying filtered block lists rather than residual bit criteria.
    def ind(left,cells):
        if not left:
            yield 0;return
        counts=Counter(i for m,e in cells for i in range(n) if m>>i&1)
        j=min((i for i in range(n) if left>>i&1),key=lambda i:(counts[i],-i))
        for m,e in cells:
            if m>>j&1:
                for z in ind(left^m,[(a,b) for a,b in cells if not a&m]):
                    yield e|z
    if R==stripe(q,l,0,0,1):
        assert sorted(rounds)==sorted(ind((1<<n)-1,blocks))
    nbr=[set() for _ in rounds];edge_count=0
    for i,r in enumerate(rounds):
        for j,s in enumerate(rounds[:i]):
            if not (r&s):nbr[j].add(i);edge_count+=1
    triples=quad=0
    for n0 in nbr:
        for j in n0:
            co=n0&nbr[j]
            triples+=len(co)
            quad+=sum(len(co&nbr[k]) for k in co)
    return len(blocks),len(rounds),(edge_count,triples,quad)

def large11_control():
    P=list(product(range(11),repeat=2));out=[]
    for l in range(2,11):
        a=(0,0);maxsize=3
        def ok(u,v):return u!=v and any(x==y for x,y in zip(line_tuple(11,l,*u),line_tuple(11,l,*v)))
        for b in ((0,1),(1,0),(10,1),(-l%11,1)):
            for c in P:
                if not (ok(a,c) and ok(b,c)) or (b[0]*c[1]-b[1]*c[0])%11==0:continue
                C=[x for x in P if all(ok(x,z) for z in (a,b,c))]
                for k in range(len(C),maxsize-3,-1):
                    if any(all(ok(x,y) for x,y in combinations(s,2)) for s in combinations(C,k)):
                        maxsize=k+3;break
        out.append(maxsize)
    return out

def main():
    for l in range(2,7):
        ss,qq=q7boards(l)
        S7=Counter(extension_degrees(7,l,R) for R in ss)
        Q7=Counter(extension_degrees(7,l,R) for R in qq)
        h=l in (2,4,6)
        assert S7=={((210,185) if h else (126,108))+( (171,64,0),):4}
        assert Q7=={((241,150) if h else (159,0))+((0,0,0),):12}
        print("F7 four misses",l,"84 stripes 588 quadratic",sorted(S7.items()),sorted(Q7.items()))
    opts=q8profiles()
    for l in range(2,8):
        bs=q8boards(l,opts)
        sig=Counter(check_board(8,l,R).count((2,)*8) for R in bs)
        assert sig=={1:112,3:112}
        print("F8 four misses",l,len(bs),"equidistributed missing-dir histogram",sorted(sig.items()))
        if l==2:
            reps,nd=q8affine_orbits(l,bs)
            fs=sorted(extension_degrees(8,l,R) for R in reps)
            assert fs==[(192,135,(219,85,0)),(344,271,(270,0,0))]
            print("F8 affine orbit reps",nd,"GL maps two orbits 112 each",fs)
            if __import__("sys").argv[1:]==["--literal-eight"]:
                assert Counter(extension_degrees(8,l,R) for R in bs)=={t:112 for t in fs}
                print("F8 literal all 224 exact extension counts",fs)
    # Exact all 6 cross-ratio values are in the orbit of 2.
    val={2}
    while True:
        vs=val|{x^1 for x in val}|{next(j for j in S if times8(x,j)==1) for x in val}
        if vs==val:break
        val=vs
    assert val==set(range(2,8))
    for q in (7,8):
        R=stripe(q,2,0,0,1)
        assert extension_degrees(q,2,R,3)[1:]==(q*(q+1)+2,(q*(q-1)+1,0,0))
    rect=frozenset((x,y) for x,y in product(range(4),repeat=2))
    assert extension_degrees(8,2,rect,3)[1:]==(270,(0,0,0))
    print("F7/F8 three misses stripe single/double",[(q,q*(q+1)+2,q*(q-1)+1) for q in (7,8)],"F8 rectangle",270,0)
    assert large11_control()==[5,4,4,4,5,4,4,4,5]
    print("F11 four-direction noncollinear maxima",large11_control())
if __name__=="__main__":main()
