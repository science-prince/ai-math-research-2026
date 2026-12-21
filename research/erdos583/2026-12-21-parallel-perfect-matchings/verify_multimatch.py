"""Literal regressions: distinct roots, labelled path uses, disjoint perfect matchings."""
from collections import Counter
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from random import Random

def wal(n):
    assert n >= 2 and n % 2 == 0
    return [[t % n for i in range(n//2) for t in (j+i,j-i-1)]
            for j in range(n//2)]

def star(n):
    return [[j,0,j+1] for j in range(1,n-1,2)] + [[0,n-1]]

def edge(u,v):
    assert u != v
    return tuple(sorted((u,v)))

def edges(P):
    return [edge(u,v) for u,v in zip(P,P[1:])]

def complete(q,first_keeps,last_keeps):
    # (base vertex path, parallel layer assigned along the entire path).
    P=wal(q)
    assert Counter(e for row in P for e in edges(row))==Counter(combinations(range(q),2))
    assert set(e for p in P for e in (edge(*p[:2]),edge(*p[-2:])))=={
        edge(i,(i+1)%q) for i in range(q)}
    assert set(t for p in P for t in (p[0],p[-1]))==set(range(q))
    out=[]
    for i,p in enumerate(P):
        for layer,keep,row in ((0,first_keeps[i],p),(1,last_keeps[i],p[::-1])):
            assert 0<=keep<q
            if keep:out.append((row[:keep+1],[layer]*keep))
    return out

def cyclic(q,k,truncate=False):
    assert 1<=k<q
    out=[]
    for i in range(k):
        p=[(i-j)%q for j in range(q)]
        if truncate and (i+1)%2:
            assert q%2==0 and k==q-1 and edge(*p[-2:])==edge(i+1,(i+2)%q)
            p=p[:-1]
        out.append((p,[i]*(len(p)-1)))
    out.append((list(range(k,-1,-1)),list(range(k-1,-1,-1))))
    return out

def req(P):
    no=[]
    roots=[]
    for v,l in P:
        assert len(v)==len(l)+1>=2 and len(v)==len(set(v))
        roots.append(v[0])
        no += [(edge(i,j),a) for i,j,a in zip(v,v[1:],l)]
    assert len(roots)==len(set(roots)) and len(no)==len(set(no))
    return set(no)

def instantiate(P,s,R):
    E=req(P); C=Counter(e for e,l in E)
    M={}
    for u,v in sorted(C):
        L=sorted(l for e,l in E if e==(u,v))
        assert len(L)<=s
        left,right,shift=(list(range(s)) for _ in range(3))
        R.shuffle(left);R.shuffle(right);R.shuffle(shift)
        es=[]
        for l,a in zip(L,shift):
            F={left[i]:right[(i+a)%s] for i in range(s)}
            assert set(F)==set(range(s)) and set(F.values())==set(range(s))
            M[(u,v,l)]=F
            M[(v,u,l)]={j:i for i,j in F.items()}
            es+=list(F.items())
        assert len(es)==len(set(es))
    return E,M

def validate(q,s,P,kind,R,want_even=False,fixture=None):
    E,M=instantiate(P,s,R)
    attach={}
    for v,layers in P:
        tracks=[]
        for i in range(s):
            t=[(v[0],i)]
            for a,b,l in zip(v,v[1:],layers):
                t.append((b,M[(a,b,l)][t[-1][1]]))
            tracks.append(t)
            assert t[0] not in attach
            attach[t[0]]=t[1:]
        assert len({v for t in tracks for v in t})==sum(map(len,tracks))
    out=[]; expected=Counter()
    for v in range(q):
        clique=kind==0 or (kind==2 and v%2)
        use=wal(s) if clique else star(s)
        expected.update(edge((v,i),(v,j)) for i,j in
                        (combinations(range(s),2) if clique else ((0,j) for j in range(1,s))))
        assert len(use)==s//2
        din=Counter(i for r in use for e in edges(r) for i in e)
        assert len(din)==s and all(d%2 for d in din.values())
        assert Counter(i for r in use for i in (r[0],r[-1]))==Counter(range(s))
        for row in use:
            t=[(v,i) for i in row]
            out.append(attach.get(t[0],[])[::-1]+t+attach.get(t[-1],[]))
    for (u,v),l in E:
        expected.update(edge((u,i),(v,j)) for i,j in M[(u,v,l)].items())
    assert len(out)==q*s//2
    assert all(len(t)>1 and len(t)==len(set(t)) for t in out)
    assert all(x==1 for x in expected.values())
    assert Counter(e for t in out for e in edges(t))==expected
    if want_even:
        deg=Counter(v for e in expected for v in e)
        assert set(deg)==set((i,j) for i in range(q) for j in range(s))
        assert set(deg.values())=={s+2*q-4}
        assert q*s-1-max(deg.values())>2 and min(deg.values())>=3
        adj={v:set() for v in deg}
        for u,v in expected:
            adj[u].add(v);adj[v].add(u)
        seen={(0,0)}; todo=[(0,0)]
        while todo:
            next_vertices=adj[todo.pop()]-seen
            seen.update(next_vertices);todo.extend(next_vertices)
        assert len(seen)==q*s
    if fixture:
        graph=[f'fibres {q}, vertices per fibre {s}; induced fibre graphs are cliques']
        for (u,v),layer in sorted(E):
            graph.append(f'interface {u}-{v} layer {layer}: '+
                         ' '.join(f'{u}:{i}-{v}:{j}' for i,j in sorted(M[u,v,layer].items())))
        graph+=['partition paths:',path_text(out).strip()]
        Path(fixture).write_text('\n'.join(graph)+'\n',encoding='ascii')
    return len(expected),len(E),out

def path_text(P):
    return ''.join(' '.join(f'{u}:{i}' for u,i in p)+'\n' for p in P)

def text_digest(P):
    return sha256(path_text(P).encode('ascii')).hexdigest()

def run():
    R=Random(58357); checks=total_edges=full_interfaces=0
    # All fixed first/last terminal choices on small complete quotients, including
    # complete-double and the all-even cyclic matching deletion among these.
    from itertools import product
    for q in range(4,12,2):
        m=q//2
        for flags in product((0,1),repeat=q):
            keep0=[q-1-flags[i] for i in range(m)]
            keep1=[q-1-flags[m+i] for i in range(m)]
            P=complete(q,keep0,keep1)
            S={edge(i-1 if i else q-1,i) for i in range(q) if not i%2}
            # e=(i-1,i) is a terminal on reversed row when row index = i mod m
            cuts={edge((j-1)%q,j) for j,f in enumerate(flags[m:]+flags[:m]) if f}
            C0=Counter(e for e,l in req(P))
            assert C0=={uv:2-int(uv in cuts) for uv in combinations(range(q),2)}
            even=cuts==S
            for s in (4,6):
                E,C,T=validate(q,s,P,(0 if even else (checks%3)),R,even,
                               "fixture-complete.txt" if even and q==s==4 else None)
                checks+=1; total_edges+=E; full_interfaces+=C
                if even and q==4 and s==4:
                    print('terminal-complete',q,s,'paths',len(T),'edges',E,'labelled interfaces',C,'digest',text_digest(T))
    # Longer terminal truncations: allow one-only prefix/suffix, two in the
    # overlap, or a middle with no interface at all.
    for q in range(4,16,2):
        for _ in range(50):
            P=complete(q,[R.randrange(q) for _ in range(q//2)],
                         [R.randrange(q) for _ in range(q//2)])
            E,C,_=validate(q,4,P,checks%3,R)
            checks+=1; total_edges+=E; full_interfaces+=C
    # Cycles with any uniform k and separate matching deletion in the maximal layer case.
    cyc_checks=0
    for q in range(4,16):
        for k in range(1,q):
            for m in (False,True) if q%2==0 and k==q-1 else (False,):
                P=cyclic(q,k,m)
                C=Counter(e for e,l in req(P))
                assert len(C)==q
                assert all(C[edge(i,(i+1)%q)]==k-int(m and i%2) for i in range(q))
                s=max(k+(k%2),4)
                E,C,T=validate(q,s,P,0 if m else checks%3,R,m,
                               "fixture-cycle.txt" if m and q==6 else None)
                checks+=1; total_edges+=E; full_interfaces+=C;cyc_checks+=1
                if m and q==6:
                    print('terminal-cycle',q,s,'paths',len(T),'edges',E,'labelled interfaces',C,'digest',text_digest(T))
    print('literal edge-partition runs',checks,'cycle runs',cyc_checks,
          'edge occurrences',total_edges,'labelled interfaces',full_interfaces)

if __name__=="__main__":
    run()
