"""Construct and verify arc-disjoint transitive triples in cyclic three-block tournaments."""
from itertools import combinations
from random import Random

def ord_pair(a,b):
    return (a,b) if a<b else (b,a)

def odd_colors(q):
    assert q%2
    return {(a,b): ((a+b)*((q+1)//2))%q for a,b in combinations(range(q),2)}

def colors(q):
    if q%2: return odd_colors(q), q
    p=q-1
    return ({(a,b): (a if b==p else ((a+b)*((p+1)//2))%p)
             for a,b in combinations(range(q),2)},p)

def model(sizes, defects, rng, strong=()):
    v=[(g,x) for g,s in enumerate(sizes) for x in range(s)]
    cyc={(g,i,((i+1)%sizes[g])) for g in strong for i in range(sizes[g])}
    out=set()
    for a,b in combinations(v,2):
        g,x=a; h,y=b
        if g==h:
            ab=True if (g,x,y) in cyc else False if (g,y,x) in cyc else bool(rng.getrandbits(1))
        elif h==(g+1)%3:
            ab=(x,y) not in defects[g]
        else:
            assert g==(h+1)%3
            ab=(y,x) in defects[h]
        out.add((a,b) if ab else (b,a))
    return out

def validate(out,T):
    seen=set()
    for t in T:
        assert len(set(t))==3
        assert sorted(sum((a,b) in out for b in t) for a in t)==[0,1,2], t
        for a,b in combinations(sorted(t),2):
            assert (a,b) not in seen
            seen.add((a,b))
    assert len(seen)==3*len(T)

def add(src,dst,color_of,where):
    return [((src,a),(src,b),(dst,where[c])) for (a,b),c in color_of.items()]

def hall_add(sizes, out, src, color_of, names, defect_pairs):
    dst=(src+1)%3
    mark={b:a for a,b in defect_pairs}
    assert len(set(mark.values()))==len(mark)==len(defect_pairs)
    partner={}
    for (a,b),c in color_of.items():
        assert (c,a) not in partner and (c,b) not in partner
        partner[c,a]=b; partner[c,b]=a
    def good(c,b):
        if b not in mark:return True
        x=mark[b]
        return (c,x) not in partner or ((src,partner[c,x]),(src,x)) in out
    used={}
    def aug(c, seen):
        for b in range(sizes[dst]):
            if good(c,b) and b not in seen:
                seen.add(b)
                if b not in used or aug(used[b],seen):
                    used[b]=c
                    return True
        return False
    for c in names:
        assert aug(c,set()), (sizes,src,defect_pairs,names)
    return add(src,dst,color_of,{c:b for b,c in used.items()})

def relabel(matching,m):
    # Permute physical vertices so the prescribed matching becomes midpoint 0.
    omitted=set(range(m))-set(sum((list(p) for p in matching),[]))
    assert len(omitted)==1
    v=[0]*m;v[0]=next(iter(omitted))
    for z,(a,b) in enumerate(matching,1):
        v[z]=a;v[-z]=b
    return {ord_pair(v[a],v[b]):c for (a,b),c in odd_colors(m).items() if c!=0}

def balanced(sizes,out,defects):
    m=max(sizes); q=m-1; count=sizes.count(m)
    if m%2==0 or count==3:
        packed=[]
        for i in range(3):
            c,n=colors(sizes[i])
            packed += hall_add(sizes,out,i,c,range(n),defects[i])
        return packed
    # Index rotation for unequal cases: C is the small part immediately before
    # a large A; B is small when there is one large part and large otherwise.
    C=next(i for i in range(3) if sizes[i]==q and sizes[(i+1)%3]==m)
    A=(C+1)%3;B=(A+1)%3
    assert sizes[C]==q and sizes[A]==m
    live=list(range(2,m))+[m]  # m is infinity
    color={(a,b): (2*live[a] if live[b]==m else live[a]+live[b])%m for a,b in combinations(range(q),2)}
    used={a:set() for a in range(q)}
    for (a,b),c in color.items():used[a].add(c);used[b].add(c)
    unused={a:set(range(m))-used[a] for a in used}
    cyc_labels=list(range(2,m))+[0]
    initial=[tuple(cyc_labels[i:i+2]) for i in range(0,q,2)]
    lookup={frozenset(s):a for a,s in unused.items()}
    T=add(C,A,color,dict(enumerate(range(m))))
    if sizes[B]==q:
        T += [((A,x),(A,y),(C,lookup[frozenset((x,y))])) for x,y in initial]
        T += hall_add(sizes,out,A,relabel(initial,m),range(1,m),defects[A])
        c,n=colors(q)
        T += hall_add(sizes,out,B,c,range(n),defects[B])
        return T
    prescribed=[(2*i,2*i+1) for i in range(q//2)]
    physical={u:v for a,b in zip(prescribed,initial) for u,v in zip(a,b)}
    physical[m-1]=1 # Missing centre colour of C's deleted edge (scaled by 2).
    T += [((A,x),(A,y),(C,lookup[frozenset((x,y))])) for x,y in initial]
    oc=odd_colors(m); removed=set(prescribed)
    T += add(A,B,{ord_pair(physical[x],physical[y]):c for (x,y),c in oc.items()
                  if (x,y) not in removed},dict(enumerate(range(m))))
    mids={oc[p] for p in prescribed}
    reserve_B=[]
    for pair in prescribed:
        x=next(x for x in pair if x not in mids); y=oc[pair]
        reserve_B.append((x,y))
        T.append(((B,x),(B,y),(A,physical[x])))
    assert len(set(sum((list(p) for p in reserve_B),[])))==q
    T += hall_add(sizes,out,B,relabel(reserve_B,m),range(1,m),defects[B])
    return T

def prescribed_free(m, forced):
    mult=1 if m%2 else 2
    target=set(forced.values())
    assert len(target)==len(forced)<=m//mult
    target |= set(list(sorted(set(range(m))-target))[:m//mult-len(target)])
    free=dict(forced)
    extras=iter(sorted(set(range(m))-set(forced)))
    for b in sorted(target):
        for _ in range(mult-list(forced.values()).count(b)):
            free[next(extras)]=b
    assert len(free)==m
    return free

def realized_colors(m, free):
    if m%2:
        return odd_colors(m),free
    c,n=colors(m)
    # Recolor a rainbow matching of m/2-1 finite consecutive edges
    # to the new color n. Each color used on a recolored edge, and n
    # itself, is then missing from exactly one pair of vertices.
    pairs=[(2*i,2*i+1) for i in range(m//2-1)]
    old=[c[p] for p in pairs]
    old_groups={k:list(p) for k,p in zip(old,pairs)}
    old_groups[n]=[m-2,m-1]
    for p in pairs: c[p]=n
    groups={b:sorted(x for x in free if free[x]==b) for b in sorted(set(free.values()))}
    r={}; f={}
    for (cold, xs),(cnew, ys) in zip(sorted(old_groups.items()),sorted(groups.items())):
        r[cold]=cnew
        f.update(zip(xs,ys))
    for a,b in zip(sorted(set(range(m))-set(r)),sorted(set(range(m))-set(r.values()))):r[a]=b
    return {ord_pair(f[a],f[b]):co for (a,b),co in c.items()},r

def exact_one(m,F):
    fs=[prescribed_free(m,dict(F)),prescribed_free(m,{b:i for i,(a,b) in enumerate(F)}),
        prescribed_free(m,{i:a for i,(a,b) in enumerate(F)})]
    out=[]
    for i in range(3):
        c,where=realized_colors(m,fs[i])
        out+=add(i,(i+1)%3,c,where)
    out+=[((0,a),(1,b),(2,i)) for i,(a,b) in enumerate(F)]
    return out

def exact_dense_even(m,F,out):
    # Every partial flip matching can be extended for column labels.
    # The additional pairs below are not flipped in the tournament.
    marked={a for a,b in F}
    h=m//2
    assert m%2==0 and len(F)>=h and len(marked)==len(F)
    assigned=dict(F)
    assigned.update(zip(sorted(set(range(m))-marked),
                        sorted(set(range(m))-set(assigned.values()))))
    U=set(range(m))-marked
    U |= set(sorted(marked)[:h-len(U)])
    V=set(range(m))-U
    assert len(U)==len(V)==h
    def descend(S):
        return sorted(S,key=lambda a:(-sum(((0,a),(0,b)) in out for b in S),a))
    # Descending outdegree orders the SCCs from source to sink.
    u=descend(U); opposed=list(reversed(descend(V)))
    v=[0]*h
    if h%2==0:
        j=h//2
        rho=[i if i<j else i+1 if i<h-1 else j for i in range(h)]
    else:
        rho=[(-i)%h for i in range(h)]
    for i in range(h):v[rho[i]]=opposed[i]
    P=[(u[i],opposed[i]) for i in range(h)]
    color={}
    fac,n=colors(h)
    for (a,b),c in fac.items():
        color[ord_pair(u[a],u[b])]=c+(h if h%2==0 else 0)
        color[ord_pair(v[a],v[b])]=c+(h if h%2==0 else 0)
    for i in range(h):
        for j in range(h):
            c=(i+j)%h if h%2==0 else (i if i==j else h+((j-i)%h)-1)
            color[ord_pair(u[i],v[j])]=c
    recolor_indices=range(h-1) if h%2==0 else range(1,h)
    exceptions={}
    for i in recolor_indices:
        e=ord_pair(*P[i])
        c=color[e]
        assert c not in exceptions
        exceptions[c]=i
        color[e]=m-1
    exceptions[m-1]=h-1 if h%2==0 else 0
    partial={i:c for c,i in exceptions.items()}
    assert len(partial)==h
    full=sorted(set(range(m))-set(exceptions))
    mate={}
    for (a,b),c in color.items():
        assert (c,a) not in mate and (c,b) not in mate
        mate[c,a]=b
        mate[c,b]=a
    def safe(c,i):
        x,y=P[i]
        if x not in marked:return x
        if y not in marked:return y
        for a in (x,y):
            if ((0,mate[c,a]),(0,a)) in out:return a
        return None
    used={}
    def aug(c,seen):
        for i in range(h):
            if i in seen or safe(c,i) is None:continue
            seen.add(i)
            if i not in used or aug(used[i],seen):
                used[i]=c
                return True
        return False
    for c in full: assert aug(c,set())
    where={}; F_chosen=[]
    for i,c in sorted(used.items()):
        y=safe(c,i); x=next(a for a in P[i] if a!=y)
        assert x in marked
        where[c]=assigned[y]
        where[partial[i]]=assigned[x]
        F_chosen.append((x,assigned[x]))
    assert len(set(where.values()))==m
    out_pack=add(0,1,color,where)
    links=[prescribed_free(m,{b:i for i,(a,b) in enumerate(F_chosen)}),
           prescribed_free(m,{i:a for i,(a,b) in enumerate(F_chosen)})]
    for i,links_i in enumerate(links,1):
        c,w=realized_colors(m,links_i)
        out_pack += add(i,(i+1)%3,c,w)
    out_pack += [((0,a),(1,b),(2,i)) for i,(a,b) in enumerate(F_chosen)]
    return out_pack

def random_match(a,b,rng,number=None):
    m=min(a,b)
    if number is None: number=rng.randrange(m+1)
    return set(zip(rng.sample(range(a),number),rng.sample(range(b),number)))

def run():
    rng=Random(20270101)
    profile={}
    def check(bucket,out,T,expect):
        validate(out,T)
        assert len(T)==expect,(bucket,len(T),expect)
        profile.setdefault(bucket,[0,0])
        profile[bucket][0]+=1;profile[bucket][1]+=len(T)
    for m in range(2,47):
        for _ in range(6):
            d=[random_match(m,m,rng) for i in range(3)]
            sizes=(m,)*3;out=model(sizes,d,rng)
            I=3*m*(m-1)//2
            check("all-three matching perturbations",out,balanced(sizes,out,d),I)
        for r in sorted({0,1,m//3,m//2,(m if m%2 else m//2)}):
            for _ in range(3):
                F=sorted(random_match(m,m,rng,r)); d=[set(F),set(),set()]
                out=model((m,)*3,d,rng)
                check("one-interface exact (odd)" if m%2 else "one-interface exact (even)",
                      out,exact_one(m,F),I+r)
        if m%2==0:
            for t in sorted({m//2,m//2+1,3*m//4,m}):
                for _ in range(8):
                    F=sorted(random_match(m,m,rng,t));d=[set(F),set(),set()]
                    out=model((m,)*3,d,rng)
                    check("one-interface exact (even, dense)",out,exact_dense_even(m,F,out),I+m//2)
        for shape in ((m,m-1,m-1),(m,m,m-1)):
            for rotate in range(3):
                sizes=shape[rotate:]+shape[:rotate]
                I=sum(s*(s-1)//2 for s in sizes)
                assert I==(sum(sizes)*(sum(sizes)-3)+5)//6
                d=[set() for _ in sizes]
                out=model(sizes,d,rng)
                check("unflipped unequal",out,balanced(sizes,out,d),I)
                i=next(i for i in range(3) if sizes[i]==m and sizes[(i+1)%3]==m-1)
                d[i]=random_match(m,m-1,rng,m-1)
                if m>=3:
                    out=model(sizes,d,rng,strong=[i])
                else:
                    # A lone unmarked row must beat the marked row in K2.
                    bad=next(iter(d[i]))[0]
                    out=model(sizes,d,rng)
                    u=(i,1-bad);v=(i,bad)
                    out.discard((v,u));out.add((u,v))
                check("unequal strong drop only",out,balanced(sizes,out,d),I)
                if m%2==0:
                    d=[random_match(sizes[i],sizes[(i+1)%3],rng) for i in range(3)]
                    out=model(sizes,d,rng,strong=[i] if m>=3 else [])
                    if m==2 and d[i]:
                        bad=next(iter(d[i]))[0];u=(i,1-bad);v=(i,bad)
                        out.discard((v,u));out.add((u,v))
                    check("unequal even maximum all seams",out,balanced(sizes,out,d),I)
    for name,(n,tri) in sorted(profile.items()): print(name,n,tri)
    print("all checks EXIT 0")

if __name__=="__main__":
    run()
