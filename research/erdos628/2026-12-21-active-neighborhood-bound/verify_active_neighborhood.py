# R46 published ten-vertex complement masks, replayed for the saturation input.
from itertools import combinations
from collections import Counter
types = [[6,57,513,306,170,90,928,848,712,452],[14,57,561,259,166,86,928,848,712,452],[14,49,553,277,170,86,928,848,712,452],[14,49,553,261,162,86,928,848,712,452],[14,49,521,261,162,82,928,848,712,452],[14,561,297,149,42,86,928,840,708,450],[14,561,281,149,46,82,928,840,708,450],[14,561,281,133,38,82,928,840,708,450],[14,897,193,113,616,344,60,774,674,402],[14,389,195,113,616,344,60,774,674,400],[30,57,561,291,135,78,928,848,712,452],[30,561,297,165,99,30,912,840,708,450]]
counts=[]
for F in types:
    assert len(F)==10 and all(q < 1024 for q in F)
    assert all(not (F[i]>>i)&1 for i in range(10))
    assert all((F[i]>>j)&1 == (F[j]>>i)&1 for i in range(10) for j in range(10))
    Q = [q for q in combinations(range(10),4)
         if all((F[i]>>j)&1 for i,j in combinations(q,2))]
    assert Q and all(F[i].bit_count()==4 for q in Q for i in q)
    counts.append(len(Q))
assert counts == [2,1,1,1,1,1,1,1,2,1,1,1]
print('R46 local complement K4 counts:',counts,'total saturated:',sum(counts))

# Independent direct enumeration for the seven-vertex residual argument.
E = list(combinations(range(7),2))
G = [0]*7
def two_classes():
    for S in range(1,128,2): # root in first side, to remove shore swap
        if all(not (G[i] & (S if (S>>i)&1 else 127^S)) for i in range(7)):
            return sorted([S.bit_count(),7-S.bit_count()])
    return None
res = Counter()
def visit(j,e):
    if e + len(E) - j < 11: return
    if j==len(E):
        assert two_classes() == [3,4]
        res[e]+=1
        return
    a,b=E[j]
    visit(j+1,e)
    if G[a]&G[b]: return
    G[a]^=1<<b; G[b]^=1<<a
    visit(j+1,e+1)
    G[a]^=1<<b; G[b]^=1<<a
visit(0,0)
assert res == {11:420,12:35},res
print('Independent labelled triangle-free seven-vertex completions:',dict(sorted(res.items())))
