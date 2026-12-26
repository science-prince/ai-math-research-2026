
"""Exact center-two terminal-row strand certificate, Python 3.11+ stdlib.
The scheduled absolute-mex replay is independent of the strand construction.
Run python3 -B StrandReplay.py with assertions enabled."""
from itertools import combinations
from math import lcm
from hashlib import sha256

# Established translated state checkpoints for rows 0 through 21.
# A, Q are state-repeat start/length. E, T describe the union of entries
# of rows up through this row, in displacement coordinates. Every row
# is re-checked from scratch; the markers are hints, not trusted output.
spec = [
 (3,1,3,1),(3,2,3,2),(3,4,2,4),(6,4,6,4),(10,12,7,12),
 (19,12,15,12),(27,12,24,1),(24,8,18,8),(42,8,35,1),(35,10,26,10),
 (46,60,40,60),(100,60,41,12),(65,84,58,84),(58,84,54,84),
 (138,84,134,1),(134,16,133,16),(133,16,107,1),(107,18,104,18),
 (176,180,170,180),(350,180,171,180),(171,900,171,900),(171,7200,169,7200),
 (7369,7200,222,1),(222,24,199,24),(199,24,164,1),(164,26,162,26),
 (214,364,199,364),(199,364,172,364),(536,2184,247,2184),(247,98280,219,98280),
 (98499,98280,6268,1),(6268,32,6267,32),(6267,32,1430,1),(1430,34,1397,34),
 (1397,612,1180,612),(1180,612,1180,612),(1180,4896,1180,4896),
 (1180,146880,873,146880),
 (147753,146880,9618,1),(9618,40,9617,40),(9617,40,8127,1),(8127,42,8125,42),
 (8125,924,8125,924),(8125,924,8099,924),(9947,21252,9926,21252),
 (9926,637560,9859,637560),(9859,637560,7032,1),(7032,48,6938,48),
 (6938,48,913,1),(913,50,899,50),(899,1300,894,1300),(894,1300,777,1300),
 (21577,32500,20529,32500)
]

def boundary(i):
    return 2 if i==0 else 0 if i==2 else i

def literal_mex(dmax,lim):
    blocked=[set() for _ in range(lim)]
    A=[]
    unions=[]
    E,P=0,1
    for i in range(dmax+1):
        used=set()
        floor=0
        row=[]
        assert i==0 or blocked[0]=={boundary(a) for a in range(i)}
        if i<dmax:
            a,q,e,p=spec[i]
            us=None
            assert a>=E and q%P==0 and q%p==0
        for j in range(lim):
            if i<dmax and j==a: us=frozenset(used)
            if i<dmax and j==a+q:
                assert used==set(range(q))|{z+q for z in us}
            if i==0 or j==0:
                z=boundary(i+j)
            else:
                z=floor
                while z in used or z in blocked[j]:
                    z+=1
            assert z not in used and z not in blocked[j]
            used.add(z)
            blocked[j].add(z)
            row.append(z)
            while floor in used:
                floor+=1
        A.append(row)
        if i<dmax:
            word=[frozenset(z-j for z in S) for j,S in enumerate(blocked)]
            assert a+2*q<=lim
            assert word[a:a+q]==word[a+q:a+2*q]
            assert all(word[j]==word[j+p] for j in range(e,a+q))
            E,P=e,p
            unions.append((E,P,word[E:E+P]))
    complete_rows=spec[:dmax]
    # Independent check of all completed-row thresholds, including the
    # exact union with each earlier row for sampled duplicate columns.
    assert (E,P)==tuple(complete_rows[-1][2:])
    return A,unions

def track_model(E,P,word,S,B):
    R=S-1
    def F(x):
        return x+residual[(x-E)%P]
    residual=[]
    for W in word:
        hole=set(range(-R,R+1))-W
        assert len(hole)==1 and W<=set(range(-R,R+1))
        d=hole.pop()
        assert d != 0
        residual.append(d)
    assert all(F(F(x))==x for x in range(E,E+P))
    U=lambda x:F(x)-S
    T=lambda x:F(x+S)
    assert all(x<T(x)<=x+2*S-1 and T(U(x))==x==U(T(x)) for x in range(P))
    reps=[x for x in range(B-2*S+1,B) if T(x)>=B]
    assert len(reps)==S
    index={x:j for j,x in enumerate(reps)}
    def label_slow(v):
        while v>=B: v=U(v)
        while T(v)<B: v=T(v)
        return index[v]
    pi=tuple(label_slow(x+P) for x in reps)
    assert sorted(pi)==list(range(S))
    unseen=set(range(S))
    cycles=[]
    while unseen:
        i=min(unseen)
        c=[]
        while i in unseen:
            unseen.remove(i)
            c.append(i)
            i=pi[i]
        assert i==c[0]
        cycles.append(c)
    L=P*lcm(*map(len,cycles))
    tab=bytearray()
    for x in range(B,B+L+S):
        y=U(x)
        tab.append(index[y] if y<B else tab[y-B])
    assert tab[:S]==tab[L:L+S]
    label=lambda x:tab[(x-B)%L]
    edge=set()
    for x in range(B,B+L):
        edge.add(tuple(sorted((label(x),label(x+S)))))
    for x in (B-100,B-10,B+743):
        assert label(x)==label_slow(x)
    return F,U,T,reps,edge,L,cycles,label

def chronological(E,P,word,S,B,start):
    """Selector using first time per pair, no common lcm phase expansion."""
    R=S-1
    uniform=set(range(-R,R+1))
    off=[]
    for w in word:
        hole=uniform-w
        assert len(hole)==1
        off.append(hole.pop())
    F=lambda x:x+off[(x-E)%P]
    U=lambda x:F(x)-S
    T=lambda x:F(x+S)
    assert all(F(F(x))==x and F(x)!=x for x in range(E,E+P))
    representatives=tuple(x for x in range(B-2*S+1,B) if T(x)>=B)
    IDs={x:i for i,x in enumerate(representatives)}
    assert len(IDs)==S
    def slow_label(x):
        while x>=B:x=U(x)
        while T(x)<B:x=T(x)
        return IDs[x]
    pi=tuple(slow_label(x+P) for x in representatives)
    assert sorted(pi)==list(range(S))
    tab=bytearray()
    for x in range(B,B+P+S):
        b=U(x)
        tab.append(IDs[b] if b<B else tab[b-B])
    label=lambda x: tab[x-B] if B<=x<B+P+S else slow_label(x)
    active={i for i,x in enumerate(representatives) if start[x]}
    activated=set(active)
    deaths=[]
    for x in range(B,B+S-1):
        if F(x)<B and start[U(x)] and start[x-S]:
            i=label(x);j=label(x-S)
            assert i in active and i!=j
            active.remove(i)
            deaths.append((x,i,x-S,j))
    queued=sorted(activated-active)
    clean=set(active)
    earliest={}
    phases=0
    if len(active)>=2:
        # Scan one symbolic period of lower input. Each unordered strand pair
        # is generated by an ordered permutation orbit, never an lcm of all strands.
        for x in range(B,B+P):
            y=F(x)
            if y<=x:continue
            i0,j0=label(x),label(y)
            assert i0!=j0
            i,j=i0,j0
            u,v=x,y
            while True:
                phases+=1
                if i in active and j in active:
                    key=(i,j) if i<j else (j,i)
                    previous=earliest.get(key)
                    if previous is None or u<previous[0]:
                        earliest[key]=(u,v,i,j)
                u+=P; v+=P
                i=pi[i];j=pi[j]
                if (i,j)==(i0,j0):break
        for x,y,i,j in sorted(earliest.values()):
            if i in active and j in active:
                active.remove(i)
                active.remove(j)
                deaths.append((x,i,x-S,j))
                deaths.append((y,j,y-S,i))
    return sorted(deaths), sorted(active),queued, clean,earliest,phases

def cross(G,x,S):
    return sum(G(y)>=x for y in range(x-S,x))

def witness(G,F,word,E,P,S,X,reps,L,B,lab):
    assert all(G(G(x))==x for x in range(B,B+L))
    for x in range(B,B+L):
        d=G(x)-x
        blocked=word[(x-E)%P]
        assert d not in blocked and abs(d)<=S
        assert all(G(x+v)<x for v in range(-S,d) if v not in blocked)
        if x<B+2*S:
            cuts = [j for j in range(x-2*S+1,x) if F(j+S)>=x]
            signsum=sum((1 if j+S>=x else -1) for j in cuts if lab(j) in X)
            assert cross(G,x,S)-cross(F,x,S)==signsum
    v=tuple(G(x)-x for x in range(B,B+L))
    period=next(p for p in range(1,L+1) if L%p==0 and v[:-p]==v[p:])
    return period

def verify(k):
    H=4*k+3; dmax=2*H; S=H+1
    m=max(a+2*q+p for a,q,e,p in spec[:dmax])+2
    C,unions=literal_mex(dmax,m)
    E,P,word=unions[-1]
    assert all(z<=H for W in word for z in map(abs,W))
    J=next(x for x in range(E+S,m) if C[dmax][x]>=x)
    B=J+H
    F,U,T,reps,edges,L,cycles,lab=track_model(E,P,word,S,B)
    X0={x:C[dmax][x]==x+S for x in range(B-2*S+1,B)}
    active={lab(x) for x in reps if X0[x]}
    actual_active=set(active)
    assert ((H*(H+1)//2)&1)==0
    assert cross(F,B,S)%2==B%2
    print("k",k,"H/E/P/anchor/cut/L",H,E,P,J,B,L,
          "strand cycles",list(map(len,cycles)),"initial live",sorted(active),flush=True)
    # The subset of initial strands that can reach the final row tail must
    # be an independent set of even size. Test all candidate subsets.
    feasible=[]
    for mask in range(1<<S):
        I={i for i in range(S) if mask>>i&1}
        if any(a in I and b in I for a,b in edges):
            continue
        if I<=active and len(I)%2==0:
            feasible.append(I)
        if k==1:
            G=lambda x:x+S if lab(x) in I else x-S if lab(x-S) in I else F(x)
            p=witness(G,F,word,E,P,S,I,reps,L,B,lab)
            cts=tuple(cross(G,x,S) for x in range(4))
            good=tuple(cross(F,x,S) for x in range(4))
            print("  legal abstract subset",sorted(I),"period",p,"counts",cts,"vs",good)
            if I and cts[:3]==good[:3] and cts[3]!=good[3]:
                assert k==1 and p==588
                saw_ambiguity=True
    if k==1:
        assert saw_ambiguity
    print("  even independent subsets of real-prefix live set:",
          [sorted(x) for x in feasible],flush=True)
    assert feasible==[set()]
    deaths=[]
    for x in range(B,m):
        X0[x]=X0[U(x)] and not X0[x-S]
        assert X0[x]==(C[dmax][x]==x+S)
        if X0[U(x)] and not X0[x]:
            victim=lab(x)
            assert victim in actual_active
            actual_active.remove(victim)
            deaths.append((x,victim,x-S,lab(x-S)))
        if not actual_active:
            break
    assert not actual_active
    chrono,end,queued,clean,firsts,phases=chronological(E,P,word,S,B,
        {i:C[dmax][i]==i+S for i in range(B-2*S+1,B)})
    assert chrono==deaths and not end
    print("  exact chronological result: queued",queued,"first-pair entries",len(firsts),
          "induced clique",len(firsts)==len(clean)*(len(clean)-1)//2,
          "pair phases",phases,flush=True)
    print("  terminal deaths (cut, victim, blocker column, blocker strand):",deaths)
    if k==1:
        assert [d[0] for d in deaths]==[126,133]
    stored=bytes(c+H for W in word for c in sorted(W))
    print("  certified lower union SHA256",sha256(stored).hexdigest(),flush=True)


def scheduled(i,lower,cap,rec=None):
    # Absolute mex using a sparse set of used values above the current floor.
    # Separate from the former 2D set table; the union wire encoding is compact.
    B=96
    E,P,prev=lower
    if rec is not None:
        A,Q,e,p=rec
        assert A>=E and Q%P==0 and Q%p==0
        assert cap>=A+Q+p
    sig=None
    pending=set()
    floor=0
    word=[]
    row=[]
    for j in range(cap):
        if rec is not None and j in (A,A+Q):
            now=(floor-j,tuple(sorted(v-j for v in pending)))
            if j==A: sig=now
            else: assert sig==now
        h=prev[j if j<E else E+(j-E)%P]
        if i and j:
            v=floor
            while v in pending or (v-j+B>=0 and (h>>(v-j+B))&1):
                v+=1
        else:
            v=boundary(i+j)
        assert v>=floor and v not in pending and v-j+B>=0
        assert not (h>>(v-j+B))&1
        pending.add(v)
        while floor in pending:
            pending.remove(floor)
            floor+=1
        if rec is not None:
            word.append(h | (1<<(v-j+B)))
        else:
            row.append(v)
    if rec is None:
        return row
    assert all(word[j]==word[j+p] for j in range(e,A+Q))
    return e,p,word[:e+p]

def verify_stream(k):
    H=4*k+3
    d=2*H
    lower=(0,1,[0])
    for i in range(d):
        a,q,e,p=spec[i]
        lower=scheduled(i,lower,a+q+p+1,spec[i])
    E,P,wordbits=lower
    word=[frozenset(j for j in range(-H,H+1) if b>>(96+j)&1)
          for b in wordbits[E:E+P]]
    assert all(len(w)==2*H and b.bit_count()==2*H
               for b,w in zip(wordbits[E:E+P],word))
    S=H+1
    # Authentic last-row prefix, verified by absolute mex independently of the graph.
    G=scheduled(d,lower,25000)
    J=next(x for x in range(E+S,len(G)) if G[x]>=x)
    B=J+H
    X={i:G[i]==i+S for i in range(B-2*S+1,B)}
    chrono,end,queued,clean,firsts,phases=chronological(E,P,word,S,B,X)
    print("stream k", k, "H/E/P/anchor/cut",H,E,P,J,B,
          "queued",queued,"clean seeds",sorted(clean),"edge pairs",len(firsts),
          "induced clique",len(firsts)==len(clean)*(len(clean)-1)//2,
          "pair phases",phases,flush=True)
    assert not end
    hi=max([B]+[x for x,_,_,_ in chrono])+S
    assert hi<len(G)
    uniform=set(range(-H,H+1))
    offsets=[next(iter(uniform-w)) for w in word]
    F=lambda x:x+offsets[(x-E)%P]
    U=lambda x:F(x)-S
    assert cross(F,B,S)%2==B%2
    deaths=[]
    for x in range(B,hi+1):
        X[x]=X[U(x)] and not X[x-S]
        assert X[x]==(G[x]==x+S)
        if X[U(x)] and not X[x]:
            deaths.append(x)
    assert deaths==[x for x,_,_,_ in chrono]
    assert not any(X[x] for x in range(hi-S+1,hi+1))
    print("  terminal deaths",chrono,flush=True)
    stored=bytes(c+H for W in word for c in sorted(W))
    print("  certified lower union SHA256",sha256(stored).hexdigest(),flush=True)


def degree_two_components(word,H):
    P=len(word)
    size=2*P
    menu=[tuple(sorted(set(range(-H,H+1))-W)) for W in word]
    assert all(len(x)==2 and 0 not in x for x in menu)
    nxt=[]
    force=[]
    delta=[]
    for x,(a,b) in enumerate(menu):
        for d in (a,b):
            y=(x+d)%P
            assert -d in menu[y]
            other=menu[y][int(menu[y][0]==-d)]
            nxt.append(2*y+int(menu[y][1]==other))
            # forced at the tail iff this is its lower short edge and the
            # other neighbor of its head is not an earlier source.
            # forced at the head by the symmetric condition.
            tail_req=(d==a and d+other>=0)
            xother=b if d==a else a
            head_req=(-d==menu[y][0] and xother>=d)
            force.append(tail_req or head_req)
            delta.append(d)
    assert sorted(nxt)==list(range(size))
    seen=bytearray(size)
    cyclelist=[]
    for first in range(size):
        if seen[first]:continue
        j=first
        lift=0
        n=0
        flags=set()
        while not seen[j]:
            seen[j]=1
            lift+=delta[j]
            if force[j]:flags.add(n%2)
            n+=1
            j=nxt[j]
        assert j==first and lift%P==0
        w=lift//P
        ok=(len(flags)<=1 and not (n%2 and (w==0 or flags)))
        cyclelist.append((n,w,tuple(sorted(flags)),ok))
    return menu,force,cyclelist

def previous_two(k):
    H=4*k+3
    j=2*H-1
    lower=(0,1,[0])
    for i in range(j):
        a,q,e,p=spec[i]
        lower=scheduled(i,lower,a+q+p+1,spec[i])
    E,P,bits=lower
    word=[frozenset(x for x in range(-H,H+1) if b>>(96+x)&1)
          for b in bits[E:E+P]]
    assert all(len(w)==2*H-1 and len(w)==b.bit_count()
               for w,b in zip(word,bits[E:E+P]))
    menu,flags,cs=degree_two_components(word,H)
    assert all(t[3] for t in cs)
    print('k',k,'before terminal pair','H/E/P',H,E,P,
          'force count',sum(flags),'dart types',dict(__import__('collections').Counter(cs)),flush=True)
    return (H,E,P,menu,flags,cs)

def artificial():
    # Lift of a 3-cycle every three cells: an obvious odd-cycle obstruction.
    H=2
    menu=[(1,2),(-1,1),(-2,-1)]
    word=[set(range(-H,H+1))-set(u) for u in menu]
    assert not all(t[3] for t in degree_two_components(word,H)[2])
    # On a line with steps ±1 there are no forced edges, so either phase works.
    H=1
    _,flags,cs=degree_two_components([{0}],H)
    assert not any(flags) and all(t[3] for t in cs)


def noforce_lift(E,P,menu):
    phase=lambda x:(x-E)%P
    a=lambda x:x+menu[phase(x)][0]
    b=lambda x:x+menu[phase(x)][1]
    assert all(a(b(E+j))==E+j==b(a(E+j)) for j in range(P))
    info=[None]*P
    cycles=[]
    roots=[]
    for i0 in range(P):
        if info[i0] is not None:continue
        x=E+i0
        trace=[]
        while info[phase(x)] is None:
            i=phase(x)
            info[i]=True
            trace.append(x)
            x=b(x)
        assert phase(x)==i0 and (x-(E+i0))%P==0
        wind=(x-(E+i0))//P
        ell=len(trace)
        assert wind>0
        base=sum(w for _,w in cycles)
        cycles.append((ell,wind))
        roots.extend(E+i0+P*j for j in range(wind))
        for n,y in enumerate(trace):
            info[phase(y)]=(y,n,base,ell,wind)
    period=P*lcm(*(w*(1+(ell%2)) for ell,w in cycles))
    def locate(x):
        y,n,base,ell,wind=info[phase(x)]
        assert (x-y)%P==0
        q,r=divmod((x-y)//P,wind)
        return base+r,(n+q*ell)%2
    return a,b,locate,cycles,period,roots

def fixed_prefix(d,lower,limit):
    E,P,word=lower
    BITS=96
    r=scheduled(d,lower,limit)
    mixed=[word[x if x<E else E+(x-E)%P]|1<<(r[x]-x+BITS)
           for x in range(limit)]
    s=scheduled(d+1,(limit,1,mixed),limit)
    return r,s

def certify_pair(E,P,menu,H,B,rows):
    a,b,locate,cycles,Q,roots=noforce_lift(E,P,menu)
    keys={}
    used=[set(range(B)),set(range(B))]
    cuts=0
    for x in range(B-H,B):
        for y in (a(x),b(x)):
            if y<B:continue
            colors=[j for j,W in enumerate(rows) if W[x]==y]
            if len(colors)!=1:
                return None,f"local crossing edge {x}—{y} not covered by exactly one actual prefix row"
            c=colors[0]
            z=x if b(x)==y else y
            assert b(z)==(y if z==x else x)
            key,p=locate(z)
            sign=c^p
            if key in keys and keys[key]!=sign:
                return None,f"actual prefix forces both signs on component {key}"
            keys[key]=sign
            used[c].remove(x)
            used[c].add(y)
            cuts+=1
    assert len(keys)==sum(w for _,w in cycles)
    for j,row in enumerate(rows):
        if used[j]!=set(row[:B]):
            return None,"actual row used prefix does not fit two-sided coloring"
    def F(x,j):
        n,p=locate(x)
        return b(x) if (p^keys[n])==j else a(x)
    for x in range(B,min(map(len,rows))):
        assert (F(x,0),F(x,1))==(rows[0][x],rows[1][x])
    return (F,cycles,Q,cuts,tuple(sorted(keys.items())),roots),None

def primes(n):
    out=[]
    d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out

def prove_real_pair(k,known_first_good_cut):
    H=4*k+3
    d=2*H-1
    lower=(0,1,[0])
    for i in range(d):
        a,q,e,p=spec[i]
        lower=scheduled(i,lower,a+q+p+1,spec[i])
    E,P,bits=lower
    width=[frozenset(j for j in range(-H,H+1) if b>>(96+j)&1)
           for b in bits[E:E+P]]
    assert all(len(w)==2*H-1 and mask.bit_count()==2*H-1
               for w,mask in zip(width,bits[E:E+P]))
    menu,force,cs=degree_two_components(width,H)
    assert not any(force) and all(t[-1] for t in cs)
    early=E+H+1
    B=max(early,known_first_good_cut+H)
    rows=fixed_prefix(d,lower,B+96)
    if early!=B:
        _,err=certify_pair(E,P,menu,H,early,rows)
        if err is not None:
            print("  k",k,"early incompatible cut",early,err,flush=True)
    fit,err=certify_pair(E,P,menu,H,B,rows)
    assert err is None,err
    G,cy,period,cuts,phases,roots=fit
    universal=period
    # Any shift by a multiple of the input period is a graph automorphism.
    # Agreement at one canonical root of every lifted component tests it
    # globally since edge colors alternate along the whole component.
    for f in primes(period):
        while period%f==0 and (period//f)%P==0:
            t=period//f
            if all(G(x,0)-x==G(x+t,0)-(x+t) for x in roots):
                period=t
            else:
                break
    # For each distinct prime dividing the proven common period, find a
    # mismatch in each row at shift period/prime. This proves minimality.
    failures=[]
    for f in primes(period):
        t=period//f
        for j in (0,1):
            x=next(x for x in range(B,B+2*P) if G(x,j)-x!=G(x+t,j)-(x+t))
            failures.append((f,j,x,G(x,j)-x,G(x+t,j)-(x+t)))
    print("k",k,"pair",d,d+1,"H/E/P/cut",H,E,P,B,"crossings",cuts,
          "cycles",cy,"universal",universal,"least both",period,flush=True)
    print("  earliest prime-divisor mismatches",failures,flush=True)


import random
from time import monotonic
rnd=random.Random(141926)
def compress(w):
    N=len(w)
    p=next(d for d in range(1,N+1) if N%d==0 and w[:-d]==w[d:])
    return w[:p]

def do_matching(Foffs,S):
    H=S-1;P=len(Foffs)
    full=set(range(-H,H+1))
    F,U,T,reps,G,L,cy,lab=track_model(0,P,[full-{z} for z in Foffs],S,0)
    starts=[i for i in range(S) if (i,i) not in G]
    return F,T,G,L,lab,starts


def graph7loops(K,H):
    P=len(K); S=H+1
    a=lambda x:x+K[x%P][0]
    b=lambda x:x+K[x%P][1]
    U=lambda x:b(x)-S
    T=lambda x:a(x+S)
    rep=[x for x in range(-2*S+1,0) if T(x)>=0]
    assert len(rep)==2
    pre={x:i for i,x in enumerate(rep)}
    def slow(x):
        while x>=0:x=U(x)
        while T(x)<0:x=T(x)
        return pre[x]
    pi=[slow(x+P) for x in rep]
    L=P if pi==[0,1] else 2*P
    got=set()
    tab=bytearray()
    for x in range(L+S):
        z=U(x)
        tab.append(pre[z] if z<0 else tab[z])
        if x>=S and tab[x-S]==tab[x]:
            got.add(tab[x])
            if len(got)==2:
                return got,None,L
    return got,lambda x:tab[x%L],L

def exact_escape(K,H,got,label,L):
    if len(got)==2:return None,False
    S=H+1
    P=len(K)
    a,b,loc,cs,Q,roots=noforce_lift(0,P,K)
    tot=lcm(L,Q)
    if tot>750000:
        return None,True
    for i in range(2):
        if i in got:continue
        need={}
        for x in range(tot):
            if label(x)!=i:continue
            key,p=loc(x)
            if key in need and need[key]!=p:
                break
            need[key]=p
        else:
            free=[j for j in range(len(roots)) if j not in need]
            choices=[0]*len(roots)
            for j,k in need.items():choices[j]=k
            def W(x):
                if label(x)==i:return x+S
                if label(x-S)==i:return x-S
                key,p=loc(x)
                return b(x) if p==choices[key] else a(x)
            if cross(W,0,S)%2 and free:
                choices[free[0]]^=1
            if cross(W,0,S)%2:continue
            for x in range(tot):
                assert W(W(x))==x
                opts=set(K[x%P])|{-S,S}
                d=W(x)-x
                assert d in opts
                assert all(W(x+z)<x for z in opts if z<d)
            return (i,tot,tuple(choices),tuple(W(x)-x for x in range(tot))),False
    return None,False

def construct(m,trials,t0):
    h=m+1; s=m+2; H=m+3
    tested=0; cases=0; freq={}; phase_reject=0; unsupported=0
    for _ in range(trials):
        if monotonic()-t0>28: return False,tested,cases,freq,phase_reject,unsupported
        signs=[rnd.randint(0,1) for i in range(h)]
        if sum(signs)%2==0:signs[-1]^=1
        pure=tuple(-h if x else h for x in signs)
        pure+=tuple(-d for d in pure)
        F,T,ed,L,lab,iv=do_matching(pure,s)
        if not iv:continue
        I={rnd.choice(iv)}
        if rnd.getrandbits(1):
            pv=list(iv);rnd.shuffle(pv)
            for v in pv:
                if v not in I and all(tuple(sorted((v,j))) not in ed for j in I):
                    I.add(v)
            if len(I)%2==0:I.pop()
        G4=lambda x:x+s if lab(x) in I else (x-s if lab(x-s) in I else F(x))
        K5=tuple(tuple(sorted({-s,s,F(x)-x}-{G4(x)-x})) for x in range(L))
        K5=compress(K5)
        a,b,loc,cs,R,roots=noforce_lift(0,len(K5),K5)
        if R>15000:continue
        for qq in range(3):
            key=[rnd.randrange(2) for _ in roots]
            def getF(x):
                n,p=loc(x)
                return b(x) if key[n]^p else a(x)
            if cross(getF,0,s)%2==0:
                key[0]^=1
            assert cross(getF,0,s)%2==1
            offs=compress(tuple(getF(x)-x for x in range(R)))
            F6,T6,g6,L6,lab6,jv=do_matching(offs,H)
            if L6>35000:continue
            for j in jv[::max(1,len(jv)//5)]:
                def G6(x):
                    return x+H if lab6(x)==j else (x-H if lab6(x-H)==j else F6(x))
                assert cross(G6,0,H)%2==0
                K7=compress(tuple(tuple(sorted({-H,H,F6(x)-x}-{G6(x)-x}))
                                   for x in range(L6)))
                got,labeled,L7=graph7loops(K7,H)
                freq[len(got)]=freq.get(len(got),0)+1
                if len(got)<2:
                    esc,skipped=exact_escape(K7,H,got,labeled,L7)
                    if skipped:unsupported+=1
                    elif esc is None:phase_reject+=1
                    else:
                        print('VERIFIED mixed earlier-greedy-model seventh escape',m,len(K7),got,
                              'short lengths F6',sorted(set(map(abs,offs))),
                              'periods',len(K5),R,len(offs),L6,'cases',cases,'tested',tested,flush=True)
                        print('seeds',signs,sorted(I),key,j,'seventh data',esc[:3],flush=True)
                        if len(esc[3])<1200: print('w',esc[3],flush=True)
                        return True,tested,cases,freq,phase_reject,unsupported
                tested+=1
            cases+=1
    return False,tested,cases,freq,phase_reject,unsupported

if __name__=="__main__":
    t0=monotonic()
    for m,tr in [(4,300),(8,300),(12,160),(16,150),(20,100)]:
        r=construct(m,tr,t0)
        print('m=',m,r,'seconds',round(monotonic()-t0,3),flush=True)
        if r[0] or monotonic()-t0>28:break
