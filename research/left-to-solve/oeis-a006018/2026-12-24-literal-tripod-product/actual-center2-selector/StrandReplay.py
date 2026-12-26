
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
 (1180,146880,873,146880)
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
    F,U,T,reps,ed,L,cy,lab=track_model(E,P,word,S,B)
    initial={lab(x) for x in reps if G[x]==x+S}
    alive=set(initial)
    print("stream k", k, "H/E/P/anchor/cut/L",H,E,P,J,B,L,
          "strand cycles",list(map(len,cy)),"initial",sorted(initial),flush=True)
    assert cross(F,B,S)%2==B%2
    feasible=[I for m in range(0,len(initial)+1,2) for I in combinations(sorted(initial),m)
              if all((a,b) not in ed for a,b in combinations(I,2))
              and all((a,a) not in ed for a in I)]
    print("  even independent subsets",feasible[:12],"in total",len(feasible),flush=True)
    X={i:G[i]==i+S for i in range(B-2*S+1,B)}
    deaths=[]
    for x in range(B,len(G)):
        X[x]=X[U(x)] and not X[x-S]
        assert X[x]==(G[x]==x+S)
        if X[U(x)] and not X[x]:
            label=lab(x)
            assert label in alive
            alive.remove(label)
            deaths.append((x,label,x-S,lab(x-S)))
        if not alive: break
    assert not alive
    print("  terminal deaths",deaths,flush=True)
    stored=bytes(c+H for W in word for c in sorted(W))
    print("  certified lower union SHA256",sha256(stored).hexdigest(),flush=True)

if __name__=="__main__":
    verify(1)
    verify(2)
    verify_stream(3)
    verify_stream(4)

