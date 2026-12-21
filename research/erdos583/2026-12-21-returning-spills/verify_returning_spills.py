from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

def edge(x,y): return (min(x,y), max(x,y))

def parameters(parts, arcs, parked):
    ids={v:i for i,C in enumerate(parts) for v in C}
    assert len(ids)==sum(map(len,parts)) and all(C and len(C)%2==0 for C in parts)
    assert all(ids[x]!=ids[y] for x,y in arcs.items()) and parked<=arcs.keys()
    if len({edge(x,y) for x,y in arcs.items()})!=len(arcs): return
    work={x:y for x,y in arcs.items() if x not in parked}
    count=[Counter(work[x] for x in C if x in work) for C in parts]
    big={}
    donors=defaultdict(list)
    for i,C in enumerate(parts):
        for v,m in count[i].items():
            if 2*m>len(C):
                assert i not in big
                big[i]=v
                donors[v].append(i)
    if any(v in work and len(D)==1 for v,D in donors.items()): return
    returns={}
    for v in parked:
        if len(donors.get(v,[]))!=1: return
        w=arcs[v]
        (i,)=donors[v]
        if ids[w]==i:
            if 2*count[ids[v]][w]>=len(parts[ids[v]]): return
            returns[i]=w
    return ids,work,count,big,donors,returns

def construct(parts, arcs, parked):
    setup=parameters(parts,arcs,parked)
    if setup is None: return
    ids,work,count,big,donors,returns=setup
    Ls=[]
    doubles=[]
    for i,C in enumerate(parts):
        a=len(C)//2
        if i in big:
            v=big[i]
            H=sorted(x for x in C if work.get(x)==v)
            T=sorted(set(C)-set(H))
            h=len(H)-a
            if i in returns:
                w=returns[i]
                assert w in T and h<a
                T.remove(w)
                T.insert(0,w)
                Q=list(zip(H[2*h:],T))
                pairs=[Q[0]]+list(zip(H[:h],H[h:2*h]))+Q[1:]
                pairs[0]=pairs[0][::-1]
                doubles.append(set(range(1,h+1)))
            else:
                pairs=list(zip(H[:h],H[h:2*h]))+list(zip(H[2*h:],T))
                doubles.append(set(range(h)))
            assert len(pairs)==a
            Ls.append([x for x,y in pairs]+[y for x,y in pairs])
        else:
            groups=defaultdict(list)
            for x in sorted(C):
                if x in work:
                    key=(0,work[x])
                elif x in parked and ids[arcs[x]]==donors[x][0]:
                    key=(0,arcs[x])
                else:
                    key=(1,x)
                groups[key].append(x)
            assert all(len(c)<=a for c in groups.values())
            Ls.append([x for key in sorted(groups) for x in groups[key]])
            doubles.append(set())
    mate={}
    for L in Ls:
        a=len(L)//2
        mate.update({x:L[(j+a)%len(L)] for j,x in enumerate(L)})
    avoided=0
    for v,D in donors.items():
        if len(D)!=1: continue
        (i,)=D
        L=Ls[i]
        x=work.get(mate[v])
        if i in returns: assert x!=returns[i]
        h=count[i][v]-len(L)//2
        S=set(L[1:1+h] if i in returns else L[:h])
        if x in S:
            z=next(y for y in parts[i] if work.get(y)==v and y not in S)
            Ls[i]=[z if y==x else x if y==z else y for y in L]
            avoided+=1
    paths=[]; spill={}; first={}; free={}
    for i,L in enumerate(Ls):
        a=len(L)//2
        if i in big:
            v=big[i]
            h=count[i][v]-a
            spill[i]=L[:h+1] if i in returns else L[:h]
        for j in range(a):
            P=[L[t%(2*a)] for k in range(a) for t in (j+k,j-k-1)]
            u,w=P[0],P[-1]
            assert (u,w)==(L[j],L[j+a])
            index=len(paths)
            if j in doubles[i]:
                v=big[i]
                assert work[u]==work[w]==v
                if j==0:
                    P.append(v)
                    first[i]=index
                else:
                    assert P[1]==L[j-1]
                    P=P[1:]+[v,u]
            else:
                if u in work: P=[work[u]]+P
                else: free[u]=(index,0)
                if w in work: P.append(work[w])
                else: free[w]=(index,1)
            paths.append(P)
    for v,D in donors.items():
        if len(D)>1:
            for i,j in zip(D,D[1:]+D[:1]):
                assert paths[first[i]][-1]==v
                paths[first[i]]+=spill[j]
        else:
            (i,)=D
            p,side=free[v]
            if side==0:
                assert paths[p][0]==v
                paths[p]=spill[i][::-1]+paths[p]
            else:
                assert paths[p][-1]==v
                paths[p]+=spill[i]
            if v in parked and i not in returns:
                assert paths[first[i]][-1]==v
                paths[first[i]].append(arcs[v])
    expected={edge(x,y) for C in parts for x,y in combinations(C,2)}
    expected|={edge(x,y) for x,y in arcs.items()}
    got=[edge(x,y) for P in paths for x,y in zip(P,P[1:])]
    assert len(paths)==len(ids)//2
    assert all(len(P)>=2 and len(P)==len(set(P)) for P in paths)
    assert len(got)==len(expected) and set(got)==expected
    return len(got),len(returns),avoided

def sized(sizes):
    out=[]; a=0
    for s in sizes:
        out.append(list(range(a,a+s)))
        a+=s
    return out

def bridge_pair(parts):
    A,D,B,C=parts
    w0,w1=A[:2]; u0,u1=D[:2]; v,b=B[:2]; z,c=C[:2]
    arcs={x:v for x in A if x!=w0}
    arcs.update({x:z for x in D if x!=u1})
    arcs.update({v:w0,w0:u0,z:u1,u1:w1,b:u0,c:w1})
    return arcs,{v,z}

def verify():
    stats=Counter()
    def run(parts,arcs,park,tag,required=False):
        out=construct(parts,arcs,park)
        if out is None:
            assert not required,(parts,arcs,park)
            return
        e,r,a=out
        stats.update({'graphs':1,'edges':e,'returns':r,'avoided':a,tag:1})
    rng=Random(453583)
    P=sized([2,2,2])
    variants=[[None]+[v for v in range(6) if v//2!=u//2] for u in range(6)]
    for imgs in product(*variants):
        A={x:y for x,y in enumerate(imgs) if y is not None}
        # All candidate park sets on the smallest partition.
        for k in range(1<<len(A)):
            M={v for i,v in enumerate(A) if (k>>i)&1}
            run(P,A,M,'tiny_oriented')
    for _ in range(512):
        P=sized([2*rng.randrange(2,10) for _ in range(4)])
        for C in P: rng.shuffle(C)
        D,marks=bridge_pair(P)
        run(P,D,marks,'two_connected_return_pairs',True)
        # Literal 2-connectivity with all internal clique edges included.
        E={edge(x,y) for C in P for x,y in combinations(C,2)}|{edge(x,y) for x,y in D.items()}
        V={x for C in P for x in C}
        adj={x:set() for x in V}
        for x,y in E: adj[x].add(y); adj[y].add(x)
        for lost in V:
            reached=set(); stack=[next(iter(V-{lost}))]
            while stack:
                x=stack.pop()
                if x in reached: continue
                reached.add(x)
                stack.extend(adj[x]-{lost}-reached)
            assert reached==V-{lost}
    for _ in range(1000):
        A,B,C=sized([2*rng.randrange(3,10) for _ in range(3)])
        rng.shuffle(A); rng.shuffle(B); rng.shuffle(C)
        v=B[0]; w=A[0]; a=len(A)//2; b=len(B)//2
        m=rng.randrange(a+1,len(A))
        H=A[1:m+1]
        D={x:v for x in H}
        D[v]=w
        # In the recipient's clique place a substantial group leading to w,
        # plus optional opposite heads from returning donor heavy vertices.
        q=rng.randrange(1,b)
        D.update({x:w for x in B[1:1+q]})
        x=min(H)
        D.update({y:x for y in B[1+q:1+q+rng.randrange(0,b)]})
        run([A,B,C],D,{v},'recipient_head_groups',True)
    # Handcrafted mandatory avoidance: augmented w group forces v opposite x=1.
    A,B=sized([8,8])
    D={x:8 for x in range(1,8)}
    D.update({8:0,9:0,10:0,11:0,12:1,13:1,14:1,15:1})
    e,r,a=construct([A,B],D,{8})
    assert r==a==1
    run([A,B],D,{8},'forced_swap',True)
    # At sharp forbidden threshold the local certificate correctly rejects.
    D[12]=0
    assert construct([A,B],D,{8}) is None
    # Smallest pair unavailable under prior R41 in any orientation:
    # an oriented unicyclic core has no sinks; only v,z can overload,
    # each all-but-one incident star receives from its unique donor.
    A,D,B,C=sized([4,4,4,4])
    P=[A,D,B,C]; arcs,park=bridge_pair(P)
    ids={x:i for i,J in enumerate(P) for x in J}
    cross=sorted(edge(x,y) for x,y in arcs.items())
    old=good=0
    for directions in product((0,1),repeat=len(cross)):
        X={}
        for (x,y),bit in zip(cross,directions):
            if bit: x,y=y,x
            if x in X: break
            X[x]=y
        else:
            good+=1
            for mask in range(4):
                Q={z for j,z in enumerate((B[0],C[0])) if (mask>>j)&1}
                result=parameters(P,X,Q)
                if result is not None:
                    if not result[-1]: old+=1
                    else: run(P,X,Q,'literal_return_orientations',True)
    assert good==2 and old==0
    print(dict(sorted(stats.items())))
    print('smallest paired fixture outdegree-one orientations:',good,'old eligible:',old)

if __name__=='__main__': verify()
