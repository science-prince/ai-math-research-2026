from fractions import Fraction as F
from itertools import combinations

E=[[301,301,301,301,213,0,0,0,0,0,0],[301,301,301,301,259,180,0,0,0,0,0],[301,301,301,301,275,223,156,0,0,0,0],[301,301,301,293,271,241,196,138,0,0,0],[213,259,275,271,259,242,214,175,124,0,0],[0,180,223,241,242,232,218,192,159,113,0],[0,0,156,196,214,218,210,198,175,145,102],[0,0,0,138,175,192,198,192,182,161,132],[0,0,0,0,124,159,175,182,177,167,148],[0,0,0,0,0,113,145,161,167,164,155],[0,0,0,0,0,0,102,132,148,155,153]]

def corner(i,j,m):
    # Radii i/300, j/300; upper angle (22/7) * m/(2*600).
    u = F(22*m,8400)
    c = u**2-u**4/12+u**6/600
    return F((i-j)**2,90000)+c*F(i*j,90000)
def fails(i,j,m):
    def ends(a):
        return (100*(a+4), 1503 if a==10 else 100*(a+5))
    return all(corner(x,y,m)<4 for x in ends(i) for y in ends(j))

for i in range(11):
    for j in range(11):
        d = E[i][j]
        assert E[j][i]==d
        if d:
            assert fails(i,j,min(d,300))
        if d==301:
            assert fails(i,j,300)
        else:
            assert not fails(i,j,d+1 if d<300 else 300)

# Independent replay: use plain subset cycles, unlike Lean's incremental
# longest-path search. No phase discretization, and no reflection pruning.
def cycle_score(xs):
    return sum(E[i][j] for i,j in zip(xs,xs[1:]+xs[:1]))

def can_extend(s,x):
    return all(cycle_score(q+(x,))<=600 for k in range(1,len(s)+1) for q in combinations(s,k))

def replay():
    layers=[(i,) for i in range(11)]
    counts=[len(layers)]
    for _ in range(6):
        layers=[s+(x,) for s in layers for x in range(s[0],11) if can_extend(s,x)]
        counts.append(len(layers))
    print("Prefix counts, no reflection pruning:",counts)
    assert not layers, layers[:3]
    assert counts == [11,57,301,1214,2135,707,0]
    print("All 121 rational threshold entries checked; no legal seven-orbit bin/phase word.")

def replay_witness():
    seed = [(480,-131),(191,-64),(493,70),(425,259),(287,113),(229,305)]
    centers = [(0,0)]
    for x,y in seed:
        for _ in range(4):
            centers.append((x,y))
            x,y=-y,x
    def dist_sq(p,q):
        return sum((x-y)**2 for x,y in zip(p,q))
    maxr=max(dist_sq(p,(0,0)) for p in centers)
    mind=min(dist_sq(p,q) for p,q in combinations(centers,2))
    assert len(set(centers))==25 and maxr==247949 and mind==40221
    assert maxr<=498**2 and 200**2 <= mind
    assert all((-y,x) in centers for x,y in centers)
    print("Sharpness: 25 centers; all 300 pairs checked; max square radius",maxr,"min square distance",mind)
if __name__=="__main__":
    replay()
    replay_witness()
