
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


def low_period_records(d,H):
    lower=(0,1,[0])
    for i in range(d):
        a,q,e,p=spec[i]
        lower=scheduled(i,lower,a+q+p+1,spec[i])
    E,P,bits=lower
    word=[frozenset(j for j in range(-H,H+1) if b>>(96+j)&1)
          for b in bits[E:E+P]]
    assert all(len(w)==d and len(w)==b.bit_count() for w,b in zip(word,bits[E:E+P]))
    return E,P,word

def largest_independent(S, edges):
    mask=[(1<<i) for i in range(S)]
    eligible=(1<<S)-1
    for i,j in edges:
        if i==j:
            eligible &= ~(1<<i)
        else:
            mask[i] |= 1<<j
            mask[j] |= 1<<i
    best=()
    def go(rem, chosen):
        nonlocal best
        if len(chosen)+rem.bit_count()<=len(best):return
        if not rem:
            if len(chosen)>len(best):best=chosen
            return
        poss=[i for i in range(S) if rem>>i&1]
        if all((rem & mask[i]).bit_count()==1 for i in poss):
            best=chosen+tuple(poss)
            return
        i=max(poss,key=lambda j:(rem&mask[j]).bit_count())
        go(rem & ~mask[i],chosen+(i,))
        go(rem & ~(1<<i),chosen)
    go(eligible,())
    return best

def sixth(k):
    H=4*k+3
    dsix=2*H-2
    E,P,word=low_period_records(dsix,H-1)
    S=H
    # The earlier union fits radius H-1 and the sixth color is the
    # unique-hole row there, with its possible long edges of length H.
    F,U,T,reps,ed,L,cy,lab=track_model(E,P,word,S,E+2*S)
    best=largest_independent(S,ed)
    Ep,Pp,K=low_period_records(dsix+1,H)
    menu=[tuple(sorted(set(range(-H,H+1))-w)) for w in K]
    assert all(len(q)==2 for q in menu)
    xs=[j for j,A in enumerate(menu) if A[-1]<H]
    assert xs and all(A[-1]>=-H for A in menu)
    cuts=[]
    for i,z in enumerate(xs):
        v=(xs[i+1] if i+1<len(xs) else xs[0]+Pp)-z
        assert 1 <= v <= 3 or 2*H-3 <= v <= 2*H-1
        cuts.append(v)
    i0=max(E,Ep)+2*H
    real={lab(x) for x in range(i0,i0+lcm(L,Pp))
          if menu[(x-Ep)%Pp][-1]<H}
    assert len(real)==1
    assert all(not (a in real and b in real) for a,b in ed)
    mult=[{j:cuts[p::2].count(j) for j in sorted(set(cuts[p::2]))} for p in (0,1)]
    assert all(any(d>=H+2 for d in M) for M in mult)
    print('k',k,'H',H,'F period',P,'full conflict graph alpha',len(best),best,
          'actual sole survivor',sorted(real), 'long-start period',Pp,
          'gap parity profiles',mult,flush=True)

if __name__=="__main__":
    for k in range(1,7):
        sixth(k)
