"""Verify packet certificates and build literal two-interface packings."""
from itertools import combinations
from pathlib import Path
from random import Random
import json,os

def mid(l):
    return [[((a+b)*(l//2+1))%l for b in range(l)] for a in range(l)]

def pbd(n,blocks):
    table=[[None]*n for _ in range(n)]
    for a in range(n):table[a][a]=a
    for B in blocks:
        assert len(set(B))==len(B) and len(B)%2==1
        op=mid(len(B))
        for i,j in combinations(range(len(B)),2):
            a,b,c=B[i],B[j],B[op[i][j]]
            assert table[a][b] is None and table[b][a] is None
            table[a][b]=table[b][a]=c
    assert all(set(row)==set(range(n)) for row in table)
    return table

def check_closed(table,L):
    for a in L:
        assert set(table[a][b] for b in L)==set(L)

def make_early(m, data):
    if m%3==0:
        return mid(m),[[i,i+m//3,i+2*m//3] for i in range(m//3)]
    if m in (7,13):
        seeds = [(0,1,3)] if m==7 else [(0,1,4),(0,2,7)]
        blocks=[sorted((a+j)%m for a in t) for j in range(m) for t in seeds]
        good = [[0,1,3]] if m==7 else [[0,1,4],[5,7,12],[2,8,10],[3,9,11]]
        return pbd(m,blocks),good
    if m==11:
        hole=list(range(6,11))
        blocks=[[a,b,6+(a if b==5 else 3*(a+b)%5)] for a,b in combinations(range(6),2)]+[hole]
        return pbd(m,blocks),[[0,1,9],[2,3,6],[4,5,10]]
    d=data[m]
    return pbd(m,d["triples"]+[d["hole"]]),d["chosen_groups"]

def direction(m,F,G,a,b):
    ga,x=divmod(a,m);gb,y=divmod(b,m)
    assert ga!=gb
    if (ga+1)%3==gb:
        return not (x==y and ((ga==0 and x in F) or (ga==1 and x in G)))
    return not direction(m,F,G,b,a)

def audit(m,F,G,triples,k):
    assert len(triples)==k
    seen=set()
    for t in triples:
        assert len(set(t))==3 and all(0<=v<3*m for v in t)
        a,b,c=sorted(t)
        g,h,i=a//m,b//m,c//m
        assert g!=i
        if g==h: assert direction(m,F,G,a,c)==direction(m,F,G,b,c)
        elif h==i: assert direction(m,F,G,a,b)==direction(m,F,G,a,c)
        else: assert not direction(m,F,G,a,b)==direction(m,F,G,b,c)==direction(m,F,G,c,a)
        for e in [(a,b),(a,c),(b,c)]:
            assert e not in seen
            seen.add(e)
    assert len(seen)==3*k

def construct(m,table,groups,F,G,cert):
    O=sorted(F&G); Z=sorted(set(range(m))-(F|G))
    labels={}
    chosen=[]
    owned={}
    # Each group is closed and groups are disjoint, even those not used.
    groups=sorted(groups,key=len,reverse=True)
    check=set()
    for L in groups:
        assert not check.intersection(L)
        check.update(L)
        check_closed(table,L)
        h=len(L)//2
        if min(len(O),len(Z))<h: continue
        o,O=O[:h],O[h:]
        z,Z=Z[:h],Z[h:]
        chosen.append((L,o,z))
    fillers=iter(sorted(set(range(m))-set(sum((p+q for _,p,q in chosen),[]))))
    triples=[]
    total=0
    for L,o,z in chosen:
        h=len(L)//2
        b=next(fillers)
        D=o+[b]+z
        labels.update(zip(L,D))
        owned.update({v:L[0] for v in L})
        ff=h+int(b in F);gg=h+int(b in G)
        sol=cert[len(L),min(ff,gg),max(ff,gg)]
        for t in sol:
            T=[]
            for a in t:
                g,x=divmod(a,len(L))
                T.append((g if ff<=gg else 2-g)*m+D[x])
            triples.append(T)
        total+=h
    labels.update(zip(sorted(set(range(m))-set(labels)),fillers))
    assert len(set(labels.values()))==len(labels)==m
    for a,b in combinations(range(m),2):
        if a in owned and b in owned and owned[a]==owned[b]:continue
        c=table[a][b]
        triples.extend([(g*m+labels[a],g*m+labels[b],((g+1)%3)*m+labels[c]) for g in range(3)])
    for a in range(m):
        if a not in owned and labels[a] in F|G:
            triples.append([labels[a],m+labels[a],2*m+labels[a]])
    target=3*m*(m-1)//2+len(F|G)+total
    assert target<=3*m*(m-1)//2+min(m,len(F)+len(G))
    audit(m,F,G,triples,target)
    return total,target

def run(D):
    cert={(d["m"],d["f"],d["g"]):d["ts"] for d in D["packets"]}
    assert len(cert)==len(D["packets"])
    for (m,a,b),ts in cert.items():audit(m,set(range(a)),set(range(b)),ts,3*m*(m-1)//2+min(m,a+b))
    data={d["n"]:d for d in D["pairwise_balanced_designs"]}
    rng=Random(202701011855)
    counts={}
    def chk(bucket,m,Q,groups,F,G,x):
        a,b=construct(m,Q,groups,F,G,cert)
        assert a==x,(bucket,m,F,G,a,x)
        counts.setdefault(bucket,[0,0])
        counts[bucket][0]+=1;counts[bucket][1]+=b
    for m in [3,7,9,11,13,15,17,21,23,27,33,39,45,51,57,63]:
        Q,L=make_early(m,data)
        for t in range(36):
            a=rng.randrange(m+1);b=rng.randrange(m+1)
            F=set(rng.sample(range(m),a));G=set(rng.sample(range(m),b))
            if t%5==0:
                a=rng.randrange(m+1)
                F=G=set(rng.sample(range(m),a))
            chk("three-label constructions",m,Q,L,F,G,min(len(F&G),m-len(F|G),len(L)))
    for s in (5,7,9):
        for stride in [3,9,15]:
            m=s*stride; Q=mid(m)
            lg=[[a+j*stride for j in range(s)] for a in range(stride)]
            small_step=m//3
            for t in range(36):
                use=stride if t<18 else stride-3
                big=lg[:use]
                occupied=set(sum(big,[]))
                small=[[j,j+small_step,j+2*small_step] for j in range(small_step)
                       if not occupied.intersection([j,j+small_step,j+2*small_step])]
                rr=rng.randrange(m+1)
                if t%3==0: F=G=set(rng.sample(range(m),rr))
                else:
                    F=set(rng.sample(range(m),rr));G=set(rng.sample(range(m),rng.randrange(m+1)))
                left=min(len(F&G),m-len(F|G))
                h=s//2
                x=h*min(use,left//h)
                x+=min(left-x,len(small))
                chk("mixed large-packet constructions",m,Q,big+small,F,G,x)
    numerics=0
    for L in [7,9]:
        for m in range(12*L+13,19998,2):
            t=6*((m-13)//(6*L));u=m-L*t
            assert t>=12 and 13<=u<=6*L+11 and u%2 and u<=L*(t-1)
            assert (L*t)%2==0 and (L*(t-1)+u)%2==0
            assert (L*L*t*(t-1)//2+L*t*u)%3==0
            numerics+=1
    print("small packets:",len(cert),"templates,",sum(map(len,cert.values())),"distinct-within-packet triangles")
    print("finite PBD literals:",len(data),"full pair covers")
    for k,v in sorted(counts.items()):print(k,*v)
    print("large GDD numerical grid:",numerics,"order/packet combinations checked")
    print("Python checks EXIT 0")

if __name__=="__main__":
    # The environment override is only for a stdin test; normal use reads the
    # accompanying certificate file, with no dynamic inputs or downloads.
    raw=os.environ.get("TT3_TEST_CERTIFICATES")
    run(json.loads(raw if raw is not None else Path(__file__).with_name("packet_certificates.json").read_text()))
