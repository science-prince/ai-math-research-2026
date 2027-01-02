"""Verify exact orbit coverage from the published compact positive receipts.
No exact-cover generator or large literal log is needed for this replay."""
from collections import Counter, defaultdict
import gzip
import json
from itertools import combinations
from pathlib import Path
from verify_circulants import S_of, is_tt, paley_proof

base=Path(__file__).resolve().parent
port=json.loads((base/'distance-portfolio.json').read_text())
direct=json.loads(gzip.decompress((base/'exceptional-packings.json.gz').read_bytes()))
for n in (7,13,19,31,37):
    key=str(n); h=n//2; V=range(n)
    E=set(combinations(V,2)); receipt=port[key]; seen=bytearray(1<<h)
    check=[]; lengths=defaultdict(list)
    # Translation places one vertex at zero. Derive distance-key realizations
    # from actual triples, not algebraic sign equations of the generator.
    for a,b in combinations(range(1,n),2):
        t=(0,a,b)
        D=tuple(sorted((min(a,n-a),min(b,n-b),min(b-a,n-b+a))))
        if len(set(D))==3:lengths[D].append(t)
    all_used=set()
    for P in receipt['portfolios']:
        assert len(P)==h//3 and sorted(x for D in P for x in D)==list(range(1,h+1))
        H=tuple(map(tuple,P))
        assert all(D in lengths for D in H)
        all_used.update(H);check.append(H)
    uncovered=set();count=0;orbitN=0
    for z in range(1<<h):
        if seen[z]:continue
        S=S_of(n,z)
        Sigs={sum(1<<(x-1) for x in {(a*s)%n for s in S} if x<=h) for a in V[1:]}
        assert min(Sigs)==z and not any(seen[x] for x in Sigs)
        for x in Sigs:seen[x]=1
        orbitN+=1
        eligible={D for D in all_used if any(is_tt(n,S,t) for t in lengths[D])}
        if not any(all(D in eligible for D in P) for P in check):uncovered.add(z)
        else:count+=len(Sigs)
    assert all(seen) and uncovered==set(receipt['exceptions'])
    exception_full=set();seen_leave=set();triangles=0
    for z,lv,rows in direct[key]:
        assert len(rows)%3==0
        S=S_of(n,z)
        covered=set()
        for j in range(0,len(rows),3):
            t=tuple(rows[j:j+3])
            assert all(x in V for x in t) and len(set(t))==3 and list(t)==sorted(t)
            assert is_tt(n,S,t)
            for e in combinations(t,2):
                assert e not in covered
                covered.add(e)
        triangles+=len(rows)//3
        if lv==[-1,-1,-1]:
            assert z in uncovered and z not in exception_full
            exception_full.add(z)
            assert covered==E
        else:
            assert (z,tuple(lv)) not in seen_leave
            seen_leave.add((z,tuple(lv)))
            assert covered==E-set(combinations(lv,2)) and not is_tt(n,S,lv)
    if n==7:
        unc={3}; assert seen_leave=={(3,L) for L in paley_proof()}
    elif n in (13,19,37):
        unc={0}
        cyclic=set()
        for t in combinations(V,3):
            if is_tt(n,S_of(n,0),t):continue
            a,b,c=t
            cyclic.add(tuple(sorted((b-a,c-b,n+a-c))))
        leaves=set()
        for z,(a,b,c) in seen_leave:
            assert z==0 and a==0 and 0<b<c<n
            leaves.add(tuple(sorted((b-a,c-b,n+a-c))))
        assert cyclic==leaves and len(leaves)==len(seen_leave)
    else:
        unc=set()
        assert not seen_leave
    assert uncovered==exception_full|unc
    print(n,'masks',len(seen),'multiplier_orbits',orbitN,'cyclic_masks',count,
          'portfolio',len(check),'literal_cases',len(direct[key]),'literal_triangles',triangles,flush=True)
print('EXIT0 compact positive certificate, with analytic upper bounds as described')
