
import itertools,json
C=10**6; D=10**15; P=3141592654
Lo=[1217,1504,2402,2402,2402,2402]
Hi=[1372,1747,2784,3072,3222,3272]
W=[[0,437455,219220,123859,0,0],[437455,0,245059,186508,149429,135171],[219220,245059,0,219756,211255,208162],[123859,186508,219756,0,205321,203226],[0,149429,211255,205321,0,199244],[0,135171,208162,203226,199244,0]]
chosen=[[1,2,5,3,4],[1,2,4,3,5],[0,1,3,2],[0,1,4,2],[0,1,5,2],[1,2,4,5,3],[1,2,5,4,3],[1,2,3,5,4],[1,2,3,4,5]]
checks=0
for i,j in itertools.combinations(range(6),2):
    k=W[i][j]
    assert k==W[j][i]>=0
    if not k: continue
    for a in (Lo[i],min(Hi[i],Hi[j])):
        b=Hi[j]
        assert 0<a<=b and 0<k<C and k*P<3141592653*C
        z=(k*P)**2
        assert (360*D**4*z-30*D**2*z**2+z**3)*(a*b) <= 360*D**6*(4000000-(b-a)**2)
        checks+=1
def pathcost(Q):
    return sum(W[i][j] for i,j in zip(Q,Q[1:]+Q[:1]))
margins=[pathcost(q)-C for q in chosen]
assert all(t>0 for t in margins)
assert set(map(tuple,chosen))==set([(0,1,x,2) for x in (3,4,5)]+[(1,2,*tail) for tail in itertools.permutations((3,4,5))])
def canonical(P):
    p=P.index(min(P)); p=P[p:]+P[:p]
    return min(tuple(p),tuple(p[:1]+list(reversed(p[1:]))))
def coset(P,Q):
    return canonical([q for q in P if q in Q])==canonical(list(Q))
def reject(P):
    G=[[0 if i==j else W[x][y]-(C if j<i else 0)
        for j,y in enumerate(P)] for i,x in enumerate(P)]
    t=[0]*len(P)
    for _ in P:
        q=[max(t[i]+G[i][j] for i in range(len(P))) for j in range(len(P))]
        if q==t:return False
        t=q
    return True
caseFour=caseFive=0
for tail in itertools.permutations(range(1,6)):
    if tail.index(1)>tail.index(2):continue
    Q=(0,*tail)
    assert any(coset(Q,z) for z in chosen)
    assert reject(Q) and reject(tuple(reversed(Q)))
    a,b=Q.index(1),Q.index(2)
    between=Q[a+1:b]
    if between:
        z=(0,1,between[0],2)
        assert pathcost(z)>C
        caseFour+=1
    else:
        F=Q[a:]+Q[1:a]
        assert F[:2]==(1,2) and pathcost(F)>C
        caseFive+=1
assert caseFour+caseFive==60
five_open=[]
for J in itertools.combinations(range(6),5):
    n=0
    for T in itertools.permutations(J[1:]):
        n+=int(not reject((J[0],*T)))
    assert n>0
    five_open.append([list(J),n])
print(json.dumps(dict(rows=checks,orders=120,ray_reflection_classes=60,four_cycle_profiles=caseFour,
    five_cycle_profiles=caseFive,cycle_margin_min=min(margins),stencil_margins=margins,
    five_inner_subprojections_with_admissible_lower_orders=five_open),sort_keys=True))
