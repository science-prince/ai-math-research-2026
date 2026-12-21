#!/usr/bin/env python3
from collections import Counter
from itertools import product
from random import Random

def solve(p,n,m,raw,a,b):
    L=tuple(range(p+1)); q=p+n+m
    R=tuple(range(p+1,p+1+q)); Z=p+1+q
    rset=set(R); row=[set() for _ in range(Z)]
    for l,j in raw:
        r=R[j]
        row[l].add(r); row[r].add(l)
    assert max(map(lambda l:len(row[l]),L))<=a and max(map(lambda r:len(row[r]),R))<=b and a+b<=p
    saturated=[]
    seen=set()
    for l in L if a+b==p and a>0 and b>0 else ():
        if l in seen or not row[l]: continue
        stack=[l]; seen.add(l); part={l}
        while stack:
            v=stack.pop()
            for u in row[v]:
                if u not in seen:
                    seen.add(u); part.add(u); stack.append(u)
        lc=sorted(part-rset); rc=sorted(part&rset)
        if all(len(row[v])==a for v in lc) and all(len(row[v])==b for v in rc):
            saturated.append((lc,rc))
    centers=[ls[0] for ls,_ in saturated[:2]]
    centers=(centers+[l for l in L if l not in centers])[:2]
    u,v=centers
    forced=[rs[0] for _,rs in saturated[2:]]
    lf=[forced[:n],forced[n:]]
    assert len(lf[1])<=m
    assert all(all(r not in row[c] for c in centers) for r in forced)
    reserved=set(forced)
    for i,target in enumerate((n,m)):
        for r in R:
            if len(lf[i])==target: break
            if r not in reserved and r not in row[centers[i]]:
                reserved.add(r); lf[i].append(r)
        assert len(lf[i])==target
    rest=[r for r in R if r not in reserved]
    assert len(rest)==p
    blue=[set() for _ in range(Z+1)]
    for l in L:
        for r in rest:
            if r not in row[l]:
                blue[l].add(r); blue[r].add(l)
    for l in centers:
        blue[l].add(Z); blue[Z].add(l)
    todo={(l,r) for l in L for r in rest if r not in blue[l]}
    additions=[]
    while todo:
        eligible=sorted((l,r) for l,r in todo if len(blue[l])+len(blue[r])>=p+2)
        assert eligible
        # In a simultaneous pass, degrees only increase, so later additions
        # are still eligible when ordered sequentially for rollback.
        for l,r in eligible:
            blue[l].add(r); blue[r].add(l); todo.remove((l,r)); additions.append((l,r))
    cycle=[Z,u]
    middle=[l for l in L if l not in centers]+[v]
    for r,l in zip(rest,middle): cycle.extend((r,l))
    switches=0
    for x,y in reversed(additions):
        blue[x].remove(y); blue[y].remove(x)
        k=cycle.index(x); h=len(cycle)
        assert blue[Z]=={u,v}
        if cycle[(k+1)%h]==y: direction=-1
        elif cycle[(k-1)%h]==y: direction=1
        else: continue
        path=[cycle[(k+i*direction)%h] for i in range(h)]
        assert path[0]==x and path[-1]==y
        i=next(i for i in range(h//2) if path[2*i+1] in blue[x] and path[2*i] in blue[y])
        cycle=[x]+path[2*i+1:]+list(reversed(path[1:2*i+1]))
        switches+=1
        assert all(cycle[(j+1)%h] in blue[z] for j,z in enumerate(cycle))
    # Verify original landing positions and original-color edges directly.
    i=cycle.index(Z)
    link=cycle[i+1:]+cycle[:i]
    assert len(link)==2*p+1 and {link[0],link[-1]}=={u,v}
    assert len(set(link+lf[0]+lf[1]))==2*p+1+n+m
    for x,y in zip(link,link[1:]):
        assert (x in rset) != (y in rset) and y not in row[x]
    for c,leaves,target in zip(centers,lf,(n,m)):
        assert c in (link[0],link[-1]) and len(leaves)==target
        assert all(r in rset and r not in row[c] for r in leaves)
    return len(saturated),len(forced),len(additions),switches

def literal_replay():
    cases=Counter(); summed=Counter()
    def go(label,p,n,m,D,a,b):
        k,f,added,sw=solve(p,n,m,D,a,b)
        cases[label]+=1
        for k0,x in zip(("saturated_components","forced_leaves","edge_insertions","switches"),(k,f,added,sw)):
            summed[k0]+=x

    # All 3x6 defect matchings, including three saturated components.
    for cols in product(range(-1,6),repeat=3):
        present=[j for j in cols if j>=0]
        if len(present)==len(set(present)):
            go("p2_all_matchings",2,2,2,{(i,j) for i,j in enumerate(cols) if j>=0},1,1)

    # All p=3, n=m=2 legal defect matrices for cap (2,1), then
    # cap (1,2) matrices with a degree-2 right vertex (avoid double-count).
    for rows in product(range(-1,4),repeat=7):
        if max(Counter(i for i in rows if i>=0).values(),default=0)<=2:
            go("p3_all_legal",3,2,2,{(i,j) for j,i in enumerate(rows) if i>=0},2,1)
    for cols in product(range(-1,7),repeat=4):
        if max(Counter(j for j in cols if j>=0).values(),default=0)==2:
            go("p3_all_legal",3,2,2,{(i,j) for i,j in enumerate(cols) if j>=0},1,2)

    for p in (2,3,4,8,16,32):
        for a,b in ((0,0),(p,0),(0,p)):
            go("zero_caps",p,2,2,set(),a,b)
    # Every admissible degree-maximum pair at p through 22, using
    # explicit unions of saturated components when a+b=p.
    rng=Random(63021)
    for p in range(2,23):
        for n,m in ((2,2),(4,7)):
            q=p+n+m
            for a in range(1,p):
                b=p-a
                M=min((p+1)//b,q//a)
                D={(i,j) for c in range(M) for i in range(c*b,(c+1)*b)
                         for j in range(c*a,(c+1)*a)}
                go("saturated_blocks",p,n,m,D,a,b)
                for bb in {b,max(1,b-1)}:
                    dl=[0]*(p+1); dr=[0]*q; D=set()
                    candidates=list(product(range(p+1),range(q)))
                    rng.shuffle(candidates)
                    for i,j in candidates:
                        if dl[i]<a and dr[j]<bb and rng.random()<.84:
                            dl[i]+=1; dr[j]+=1; D.add((i,j))
                    go("mixed_random",p,n,m,D,a,bb)
    assert cases["p2_all_matchings"]==229
    assert summed["forced_leaves"]>0 and summed["switches"]>0
    print(sorted(cases.items()))
    print(sorted(summed.items()))

if __name__=='__main__':
    literal_replay()
