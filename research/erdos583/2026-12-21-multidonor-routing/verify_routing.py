from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

def edge(x,y):
    return (min(x,y),max(x,y))

def path_edges(P):
    return [edge(x,y) for x,y in zip(P,P[1:])]

def load_groups(parts, tail):
    out = {}
    for i,A in enumerate(parts):
        count = Counter(tail[u] for u in A if u in tail)
        big = [(v,m) for v,m in count.items() if 2*m>len(A)]
        assert len(big)<=1
        if big:
            v,m = big[0]
            out[i] = (v,m)
    return out

def automatic_parking(parts, tail):
    groups=load_groups(parts,tail)
    donor_count=Counter(v for v,m in groups.values())
    return set(tail) & {v for v in donor_count if donor_count[v]==1}

def pack(parts, tail, park):
    part = {x:i for i,A in enumerate(parts) for x in A}
    assert len(part)==sum(map(len,parts)) and all(A and len(A)%2==0 for A in parts)
    assert all(part[x]!=part[y] for x,y in tail.items())
    if len({edge(x,y) for x,y in tail.items()})<len(tail):
        return None  # an oppositely directed duplicate is not an orientation
    work = {x:y for x,y in tail.items() if x not in park}
    donors = defaultdict(list)
    overload=load_groups(parts,work)
    for i,(v,m) in overload.items():
        donors[v].append(i)
    if not all(v in tail and len(donors.get(v,()))==1
               and part[tail[v]]!=donors[v][0] for v in park):
        return None
    if any(len(D)==1 and v in work for v,D in donors.items()):
        return None
    pairs = []
    for i,A in enumerate(parts):
        a=len(A)//2
        if i in overload:
            v,m=overload[i]; h=m-a
            heavy = [u for u in A if work.get(u)==v]
            other = [u for u in A if work.get(u)!=v]
            z=list(zip(heavy[:h],heavy[h:2*h]))+list(zip(heavy[2*h:],other))
        else:
            labels=sorted(A,key=lambda u:(u not in work,work.get(u,u),u))
            z=list(zip(labels[:a],labels[a:]))
        assert len(z)==a
        pairs.append(z)
    mate={x:y for z in pairs for x,y in z+[(v,u) for u,v in z]}
    avoided=0
    for v,D in donors.items():
        if len(D)!=1:
            continue
        i,=D
        f=work.get(mate[v]); h=overload[i][1]-len(pairs[i])
        S={x for x,y in pairs[i][:h]}
        if f in S:
            spare=next(x for x in parts[i] if work.get(x)==v and x not in S)
            pairs[i]=[tuple(spare if t==f else f if t==spare else t for t in z)
                      for z in pairs[i]]
            avoided+=1
    paths=[]; first={}; free={}; spill={}
    for i,z in enumerate(pairs):
        a=len(z)
        L=[x for x,y in z]+[y for x,y in z]
        if i in overload:
            v,m=overload[i]; h=m-a
            spill[i]=L[:h]    # attaches directly after v
        else:
            v=None; h=0
        for j,(x,y) in enumerate(z):
            P=[L[t%(2*a)] for k in range(a) for t in (j+k,j-k-1)]
            assert P[0]==x and P[-1]==y
            idx=len(paths)
            if j<h:
                assert work[x]==work[y]==v
                if j==0:
                    P=P+[v]
                    first[i]=idx
                else:
                    assert P[1]==L[j-1]
                    P=P[1:]+[v,x]
            else:
                if x in work:
                    P=[work[x]]+P
                else:
                    free[x]=(idx,0)
                if y in work:
                    P=P+[work[y]]
                else:
                    free[y]=(idx,1)
            assert len(P)==len(set(P))
            paths.append(P)
    for v,D in donors.items():
        if len(D)>1:
            for i,j in zip(D,D[1:]+D[:1]):
                assert i!=j and paths[first[i]][-1]==v
                paths[first[i]] += spill[j]
        else:
            i,=D
            idx,side=free[v]
            if side==0:
                assert paths[idx][0]==v
                paths[idx] = spill[i][::-1]+paths[idx]
            else:
                assert paths[idx][-1]==v
                paths[idx] += spill[i]
            if v in park:
                assert paths[first[i]][-1]==v
                paths[first[i]].append(tail[v])
    expected={edge(x,y) for A in parts for x,y in combinations(A,2)}
    expected.update(edge(x,y) for x,y in tail.items())
    edges=[e for P in paths for e in path_edges(P)]
    assert len(paths)==sum(map(len,parts))//2
    assert all(len(P)==len(set(P)) and len(P)>=2 for P in paths)
    assert len(edges)==len(set(edges)) and set(edges)==expected
    return len(edges),sum(len(V)>1 for V in donors.values()),len(park),avoided

def verify():
    stats=Counter()
    def run(A,D,park=None,tag='other',required=False):
        if park is None:
            park=automatic_parking(A,D)
        out=pack(A,D,park)
        if out is None:
            assert not required
            return
        edges,multi,parked,avoid=out
        stats.update({tag:1,'edges':edges,'multi_heads':multi,
                      'parked_arcs':parked,'avoidance':avoid})
    rng=Random(41583)
    A=[list(range(2*i,2*i+2)) for i in range(3)]
    choice=[[None]+[v for v in range(6) if u//2!=v//2] for u in range(6)]
    for img in product(*choice):
        D={u:v for u,v in enumerate(img) if v is not None}
        run(A,D,tag='all_2_2_2')
        park={u for u in D if rng.randrange(3)==0}
        run(A,D,park,tag='small_arbitrary_park')
    for _ in range(1000):
        k=rng.randrange(3,9)
        A=[]; offset=0
        for i in range(k):
            a=2*rng.randrange(2,10)
            B=list(range(offset,offset+a)); offset+=a
            rng.shuffle(B); A.append(B)
        V=[p[0] for p in A]
        D={u:V[i+1] for i,p in enumerate(A[:-1]) for u in p}
        run(A,D,tag='heavy_chains',required=True)
        D={u:V[(i+1)%k] for i,p in enumerate(A) for u in p}
        run(A,D,tag='heavy_rings',required=True)
        # Universal apex. Two or more donor cliques, possibly non-sink.
        c=rng.randrange(k); v=V[c]
        D={u:v for i,p in enumerate(A) if i!=c for u in p}
        q=rng.choice(list(D))
        del D[q]; D[v]=q
        run(A,D,tag='multidonor_apex',required=True)
    for _ in range(500):
        A=[list(range(6*i,6*i+6)) for i in range(4)]
        for X in A: rng.shuffle(X)
        v=A[2][0]; w=A[3][0]
        D={u:v for u in A[0]+A[1]} | {u:w for u in A[2]} | {w:A[0][0]}
        run(A,D,tag='mixed_route',required=True)
    # Two spills onto both ends of one receiver path, under relabeling.
    for _ in range(100):
        A=[list(range(4*i,4*i+4)) for i in range(3)]
        D={x:8 for x in A[0]} | {x:10 for x in A[1]}
        for X in A: rng.shuffle(X)
        run(A,D,tag='two_ended',required=True)
    # Source 0 has a single recipient; its preferred spill label equals
    # the appended opposite head x=0, so a heavy-label swap is necessary.
    A=[list(range(6*i,6*i+6)) for i in range(3)]
    D={u:9 for u in A[0]} | {6:0,9:12}
    run(A,D,tag='forced_avoidance',required=True)
    assert stats['multi_heads']>=1000 and stats['parked_arcs']>=2000
    assert stats['avoidance']>0
    print(dict(sorted(stats.items())))

if __name__=='__main__':
    verify()
