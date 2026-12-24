from itertools import combinations, permutations
from random import Random

def edge(a,b):
    assert a!=b
    return (a,b) if a<b else (b,a)

def inventory(rows):
    out=set()
    for row in rows:
        assert len(row)>=2 and len(set(row))==len(row), row
        for a,b in zip(row,row[1:]):
            e=edge(a,b)
            assert e not in out,e
            out.add(e)
    return out

def ordered_quotient(n, match):
    assert len(set(match))==len(match)
    for a,b in match:
        assert 0<=a<b<n
    rho=[[0]*n for _ in range(n)]
    burden=[0]*n
    for r in range(n):
        rho[r][r]=1
        furthest={r:0}
        for i in range(r,n):
            if not rho[r][i]: continue
            for a,b in match:
                if a==i:
                    rho[r][b]+=rho[r][i]
        for i in range(r,n):
            if i not in furthest: continue
            for a,b in match:
                if a==i:
                    furthest[b]=max(furthest.get(b,0),furthest[i]+rho[r][b]-1)
        burden[r]=max(furthest.values())
    return rho,burden

def cover_match(sets):
    n=len(sets); assert n%2==0
    adj=lambda a,b: a!=b and not (sets[a]&sets[b])
    deg=[sum(adj(a,b) for b in range(n)) for a in range(n)]
    assert min(deg)>=n//2,deg
    todo=set(range(n));pairs=[]; augment=0
    while todo:
        u=min(todo)
        ds=sorted(todo-{u})
        v=next((x for x in ds if adj(u,x)),None)
        if v is not None:
            pairs.append((u,v)); todo-={u,v}; continue
        v=ds[0]
        j=next((j for j,(x,y) in enumerate(pairs)
                   if (adj(u,x) and adj(v,y)) or (adj(u,y) and adj(v,x))),None)
        assert j is not None, (deg,u,v,pairs)
        x,y=pairs.pop(j)
        if not (adj(u,x) and adj(v,y)):x,y=y,x
        pairs.extend(((u,x),(v,y))); todo-={u,v};augment+=1
    assert len(pairs)==n//2 and set(sum((list(p) for p in pairs),[]))==set(range(n))
    assert all(adj(a,b) for a,b in pairs)
    return pairs,augment, n-1-min(deg)

def construct(sizes, match, rng=None, internally_cliques=True, use_bound=True):
    n=len(sizes); rho,B=ordered_quotient(n,match)
    if use_bound: assert all(b<s//2 for s,b in zip(sizes,B))
    if not internally_cliques: assert not any(B)
    assert all(s>0 and s%2==0 for s in sizes)
    starts=[0]
    for s in sizes:starts.append(starts[-1]+s)
    owner=[i for i,s in enumerate(sizes) for _ in range(s)]
    N=len(owner);incoming=[[] for _ in owner];outgoing=[[] for _ in owner]
    crossings=[]
    for (a,b),pairs in sorted(match.items()):
        assert pairs
        assert len(set(x for x,y in pairs))==len(pairs)
        assert len(set(y for x,y in pairs))==len(pairs)
        for x,y in pairs:
            assert 0<=x<sizes[a] and 0<=y<sizes[b]
            u=starts[a]+x; v=starts[b]+y
            k=len(crossings);crossings.append((u,v))
            outgoing[u].append(k);incoming[v].append(k)
    assert len(set(crossings))==len(crossings)
    succ={};roots={}
    for v in range(N):
        left,right=incoming[v],outgoing[v]
        assert len(right)<=len(left)+1
        if rng:rng.shuffle(left);rng.shuffle(right)
        for a,b in zip(left,right): succ[a]=b
        if len(right)>len(left):roots[v]=right[-1]
    tracks=[[] for _ in owner]; cycle_count=0; edges_seen=set()
    for v,k in roots.items():
        assert crossings[k][0]==v
        t=[v]
        while True:
            assert k not in edges_seen
            edges_seen.add(k)
            a,b=crossings[k]
            assert t[-1]==a and owner[a]<owner[b]
            t.append(b)
            if k not in succ:break
            k=succ[k]
        tracks[v]=t[1:]
    assert len(edges_seen)==len(crossings)
    allrows=[];aug=0;conf=0; dense=0
    total_bound_checks=0
    for i,s in enumerate(sizes):
        x=starts[i]
        arms=[set(tracks[v]) for v in range(x,x+s)]
        if use_bound:
            for j,t in enumerate(arms):
                conflicts=sum(bool(t&u) for k,u in enumerate(arms) if k!=j)
                charge=sum(rho[i][owner[v]]-1 for v in t)
                assert 0<=conflicts<=charge<=B[i]
                total_bound_checks+=1
        if internally_cliques:
            pairs,a,c=cover_match(arms);aug+=a;conf=max(conf,c)
            m=s//2
            label=[u+x for u,v in pairs]+[v+x for u,v in pairs]
            rows=[[label[(r+(j//2 if j%2==0 else -(j+1)//2))%s]
                 for j in range(s)] for r in range(m)]
            assert inventory(rows)==set(combinations(range(x,x+s),2))
        else:
            assert all(not (arms[a]&arms[b]) for a,b in combinations(range(s),2))
            rows=[[x+j,x+j+1] for j in range(0,s,2)]
        for row in rows:
            joined=tracks[row[0]][::-1]+row+tracks[row[-1]]
            allrows.append(joined)
    expected=set(crossings)
    for i,s in enumerate(sizes):
        x=starts[i]
        if internally_cliques:expected.update(combinations(range(x,x+s),2))
        else:expected.update((x+j,x+j+1) for j in range(0,s,2))
    assert inventory(allrows)==expected
    assert 2*len(allrows)==N
    return (N,len(crossings),len(expected),aug,conf,total_bound_checks)

def generated(n, arcs, sizes, rng):
    m={a:[] for a in arcs}; ins=[[0]*s for s in sizes]
    for i in range(n):
        s=sizes[i];out=[0]*s
        rest=[b for a,b in arcs if a==i]
        force=list(range(s));rng.shuffle(force)
        for j,b in enumerate(rest):
            v=force[j]; w=rng.randrange(sizes[b])
            m[i,b].append((v,w));out[v]+=1;ins[b][w]+=1
        for b in rest:
            ua={x for x,y in m[i,b]}; ub={y for x,y in m[i,b]}
            aa=[x for x in range(s) if x not in ua and out[x]<ins[i][x]+1]
            bb=[y for y in range(sizes[b]) if y not in ub]
            rng.shuffle(aa);rng.shuffle(bb)
            t=rng.randrange(min(len(aa),len(bb))+1)
            for x,y in zip(aa[:t],bb[:t]):
                m[i,b].append((x,y));out[x]+=1;ins[b][y]+=1
    return m

def diamond(d,s,clique_gadget=False):
    start=4 if clique_gadget else 0
    m={}
    if clique_gadget:
        for a,b in combinations(range(4),2):
            m[a,b]=[(b-(b>a),a-(a>b))]
        m[3,4]=[(3,0)]
    for i in range(d):
        j=start+3*i
        for e in (0,1):
            m[j,j+1+e]=([(x+e*(s//2),x) for x in range(s//2)]
                if i==0 else [(x,x) for x in range(s)])
            m[j+1+e,j+3]=[(x,x) for x in range(s)]
    return [s]*(3*d+1+start),m

def butterfly(d,s):
    width=1<<d
    m={}
    for j in range(d):
        for x in range(width):
            for e in (0,1):
                a=j*width+x
                b=(j+1)*width+(x^(e<<j))
                m[a,b]=([(z,z) for z in range(e*s//2,(e+1)*s//2)] if j==0 else
                         [(z,(z+3*j+e+x)%s) for z in range(s)])
    return [s]*((d+1)*width),m

def balance_order(n, edges, order):
    order=list(order)
    where={a:i for i,a in enumerate(order)}
    inc={}; out={}
    for x,y in edges:
        if where[x[0]]>where[y[0]]: x,y=y,x
        out[x]=out.get(x,0)+1; inc[y]=inc.get(y,0)+1
    return all(c<=inc.get(x,0)+1 for x,c in out.items())

def greedy_order(n, edges, s):
    inc={}; out={}; adj={}
    for x,y in edges:
        for a,b in ((x,y),(y,x)):
            out[a]=out.get(a,0)+1; adj.setdefault(a,[]).append(b)
    unseen=set(range(n)); order=[]
    while unseen:
        i=next((i for i in sorted(unseen) if all(out.get((i,j),0)<=inc.get((i,j),0)+1
                                              for j in range(s))),None)
        if i is None:
            assert all(any(out.get((i,j),0)>inc.get((i,j),0)+1 for j in range(s))
                       for i in unseen)
            return None
        unseen.remove(i);order.append(i)
        for j in range(s):
            for v in adj.get((i,j),[]):
                if v[0] in unseen:
                    out[v]-=1;inc[v]=inc.get(v,0)+1
    return order

def orientation_checks(rng):
    for n in (3,4):
        sides=[((a,x),(b,y)) for a,b in combinations(range(n),2) for x in range(2) for y in range(2)]
        orderlist=list(permutations(range(n)))
        samples=range(1<<len(sides)) if n==3 else [rng.randrange(1<<len(sides)) for _ in range(4000)]
        hits=fail=0
        for mask in samples:
            es=[e for i,e in enumerate(sides) if mask>>i&1]
            g=greedy_order(n,es,2)
            assert (g is not None)==any(balance_order(n,es,o) for o in orderlist)
            if g is None: fail+=1
            else:
                assert balance_order(n,es,g)
                hits+=1
        print("balance_greedy", n,hits,fail)

def run():
    rng=Random(5831222)
    ncase=ambig=oddcase=edges=augments=zero=checks=0
    for n in range(1,6):
        ps=list(combinations(range(n),2))
        for mask in range(1<<len(ps)):
            a=[e for i,e in enumerate(ps) if mask>>i&1]
            rho,B=ordered_quotient(n,a)
            sizes=[2*max(4,b+1)+2*rng.randrange(3) for b in B]
            m=generated(n,a,sizes,rng)
            x=construct(sizes,m,rng)
            ncase+=1;ambig+=bool(x[4]);edges+=x[2];augments+=x[3];checks+=x[5]
            if not any(B):
                y=construct(sizes,m,rng,False)
                oddcase+=1;edges+=y[2];checks+=y[5]
            else: zero+=not x[4]
    print("dag_replays",ncase,"with_real_conflicts",ambig,"arbitrary_odd_matching_fibre_replays",oddcase,
          "multi_route_without_actual_conflicts",zero,"exact_edges",edges,"augmentations",augments,"bound_checks",checks)
    count=0
    for d in range(1,6):
        rho,B=ordered_quotient(3*d+1,diamond(d,4)[1])
        assert B[0]==3*((1<<d)-1)-2*d
        s=2*(max(B)+1)
        x=construct(*diamond(d,s),rng)
        assert x[1]==(4*d-1)*s and x[4]>=1
        if d>=3:assert x[1]>x[0]
        print("diamonds_route_bound",d,s,x)
        count+=1
    for d in range(1,13):
        for s in (4,6,8,14,20):
            x=construct(*diamond(d,s,True),None,True,False)
            assert x[4]==1 and x[1]==(4*d-1)*s+7
            if d>=6: assert x[1]>x[0]
            count+=1
    print("diamond_families",count,"non_nesting_dense_examples",35)
    bcases=bedges=0
    for d in range(1,7):
        for s in (4,6,10):
            sz,m=butterfly(d,s)
            assert not any(ordered_quotient(len(sz),m)[1])
            assert all(max(r)==1 for r in ordered_quotient(len(sz),m)[0])
            x=construct(sz,m,rng,False)
            assert x[1]==(2*d-1)*(1<<d)*s
            if d>=3: assert x[1]>x[0]
            bcases+=1;bedges+=x[2]
    print("single_route_butterflies",bcases,"edges",bedges)
    orientation_checks(rng)
if __name__=="__main__":run()
