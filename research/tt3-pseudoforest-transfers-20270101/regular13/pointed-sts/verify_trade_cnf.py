"""Audit a pointed STS census, the precise semantic source of each used
input clause, and the correspondence with the exceptional regular roots.
This script does not call a SAT solver or the exact-cover generator."""
from itertools import combinations, permutations
from fractions import Fraction
from math import factorial
from pathlib import Path
import struct, sys

E=list(combinations(range(13),2))
T=list(combinations(range(13),3))
C=len(E)
all_e={frozenset(e) for e in E}
by_id={t:i for i,t in enumerate(T)}
e_var={e:i for i,e in enumerate(E,1)}
T_es=[set(combinations(t,2)) for t in T]
mate=[(2*i,2*i+1) for i in range(6)]
root=[(a,b,12) for a,b in mate]
idx={sum(1<<p for p in t):1<<i for i,t in enumerate(T)}

def read_bases(f):
    out=[]
    for line in Path(f).read_text().splitlines():
        if line.startswith('BASE '):
            _,k,_,n,_,s,_,*t=line.split()
            assert int(k)==len(out)
            B=tuple(tuple(map(int,y.split(','))) for y in t)
            assert len(B)==20 and tuple(sorted(set(B)))==B
            Q=[frozenset(e) for x in B+tuple(root) for e in combinations(x,2)]
            assert len(Q)==78 and len(set(Q))==78 and set(Q)==all_e
            out.append((B,int(n),int(s)))
    return out

def audit_orbits(bases):
    covered=set()
    for k,(B,n,s) in enumerate(bases):
        orbit=set()
        for order in permutations(range(6)):
            for flips in range(64):
                p=[1<<(2*order[i//2]+((flips>>(i//2)&1)^(i%2))) for i in range(12)]
                q=0
                for a,b,c in B:
                    q|=idx[p[a]|p[b]|p[c]]
                orbit.add(q)
        assert len(orbit)==n and len(orbit)*s==46080 and covered.isdisjoint(orbit)
        covered.update(orbit)
        print('independent pointed orbit',k,'size',len(orbit),'stabilizer',s)
    all_labeled=Fraction(factorial(13),39)+Fraction(factorial(13),6)
    mate_choices=factorial(12)//(64*factorial(6))
    assert all_labeled/mate_choices==len(covered)==115200
    print('independent known-total reconciliation',len(covered),'fixed-matching packings')

def semantic_audit(path,B):
    S={by_id[t] for t in B}
    p=[]
    for t,vertices in enumerate(T):
        e=list(combinations(vertices,2))
        for x in range(8):
            z=tuple((-1 if x>>i&1 else 1)*e_var[y] for i,y in enumerate(e))
            cyc=(x==0b101 or x==0b010)
            p.append(frozenset((*z,(C+t+1)*(1 if cyc else -1))))
    sem=set(p)
    raw=Path(path).read_text().splitlines()
    a,b,n,k=raw[0].split()
    assert (a,b,n)==('p','cnf','364') and len(raw)==int(k)+1
    nfn=ncore=ntrade=ntri=0
    dup=set()
    for l in raw[1:]:
        *cl,end=map(int,l.split())
        assert end==0 and cl and len(set(cl))==len(cl) and frozenset(cl) not in dup
        dup.add(frozenset(cl))
        if len(cl)==4 and frozenset(cl) in sem:
            nfn+=1
        elif len(cl)==1 and -cl[0]-C-1 in S:
            ncore+=1
        else:
            assert 2<=len(cl)<=5 and all(C<j<=C+len(T) for j in cl)
            D=[j-C-1 for j in cl]
            assert set(D).isdisjoint(S)
            used=set()
            for j in D:
                assert used.isdisjoint(T_es[j]);used.update(T_es[j])
            clash={k for k in S if not T_es[k].isdisjoint(used)}
            assert len(clash)<=3 and len(S-clash)+len(D)>=22
            ntrade+=1
            ntri+=len(D)
    print('independent CNF',path, 'truth-table',nfn,'core units',ncore,'literal trades',ntrade,'trade triangles',ntri)
    assert nfn and ncore and ntrade

def exceptional():
    p=Path('../near-regular')
    q=Path('../puncture')
    B=[l.split() for l in (p/'exceptional-bases.dat').read_text().splitlines()]
    rows=(q/'pilot-ex.txt').read_text().splitlines()
    packs=(q/'pilot-ex.wit').read_bytes()
    caps=[tuple(map(int,l.split())) for l in (p/'center-caps.dat').read_text().splitlines()]
    assert len(B)==11 and [x[2] for x in B]==rows and len(packs)==54*11 and len(caps)==10
    by_cat={int(r[0]):idx for idx,r in enumerate(B)}
    for i,(cat,n,arcs,*tt) in enumerate(B):
        s,trash,*tris=struct.unpack('<BB26H',packs[i*54:(i+1)*54])
        assert len(arcs)==78 and s in (2,3,4) and trash==0
        assert n==('24' if s==4 else '25') and list(map(int,tt))==tris[:int(n)]
    for cat,vertex,maximum in caps:
        i=by_cat[cat]
        assert 0<=vertex<13 and int(B[i][1])-6==maximum
    print('exception pin reconciliation',len(B),'regular bases,',len(caps),'exact exceptional semi-regular punctures')

if __name__=='__main__':
    B=read_bases(sys.argv[1])
    assert len(B)==5
    audit_orbits(B)
    for i,p in enumerate(sys.argv[2:]):
        semantic_audit(p,B[i][0])
    assert len(sys.argv)==7
    exceptional()
    print('EXIT0 independent five pointed classes, CNF semantics, and exceptional base provenance')
