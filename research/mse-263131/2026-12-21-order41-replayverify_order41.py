from itertools import combinations
from collections import Counter, defaultdict
from math import comb
P=41
X,Y=(0,1,4,11,29),(0,2,8,17,22)
def canon(B):
    return min(tuple(sorted((b-a)%P for b in B)) for a in B)
def rep(B):
    for k in range(1,len(B)):
        d=(B[(k+1)%len(B)]-B[k])%P
        if d<B[1]: return False
        if d==B[1] and tuple((b-B[k])%P for b in B[k:]+B[:k])<B: return False
    return True
def orbits(k):
    return (B for t in combinations(range(1,P),k-1) if rep(B:=(0,)+t))
def base_pairs():
    index=defaultdict(list)
    total=0
    for B in orbits(5):
        total+=1
        D=frozenset(min(b-a,P+a-b) for a,b in combinations(B,2))
        if len(D)==10: index[D].append(B)
    assert total==comb(41,5)//41==18278
    assert len(index)==2024 and sum(map(len,index.values()))==4048
    full=frozenset(range(1,21))
    raw={(A,B) for D,S in index.items() for A in S for B in index.get(full-D,()) if A<B}
    norm={tuple(sorted((canon(tuple(r*a%P for a in X)),canon(tuple(r*b%P for b in Y))))):r for r in range(1,P)}
    assert len(raw)==8 and set(norm)==raw
    assert tuple(sorted(map(canon,((0,7,10,11,23),(0,5,14,20,22))))) in raw
    print('One affine class; eight translation-class pairs with multiplying units:',norm)
def triple(a,b,c):
    x,y,z=b-a,c-b,P+a-c
    return min(x*P+x+y,y*P+y+z,z*P+z+x)
def rowset(B):
    return [triple(*t) for t in combinations(B,3)]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def search():
    exclude=set(rowset(X)+rowset(Y))
    assert len(exclude)==20
    ids={n:i for i,n in enumerate(B[1]*P+B[2] for B in orbits(3) if B[1]*P+B[2] not in exclude)}
    assert len(ids)==240
    counts=Counter(); rows=[0]*len(ids); cols=[]
    for B in orbits(6):
        counts['base']+=1
        T=rowset(B)
        if any(a not in ids for a in T): counts['blocked']+=1; continue
        if len(set(T))!=20: counts['repeat']+=1; continue
        col=tuple(ids[a] for a in T)
        for i in col: rows[i]|=1<<len(cols)
        cols.append(col); counts['eligible']+=1
    assert counts==dict(base=109668,blocked=97182,repeat=4080,eligible=8406)
    masks=[]; conflicts=[]
    for col in cols:
        mask=bad=0
        for i in col: mask|=1<<i; bad|=rows[i]
        masks.append(mask); conflicts.append(bad)
    nodes=Counter()
    def visit(left,live,depth):
        nodes[depth]+=1
        if left==0: return True
        if live.bit_count()*20<left.bit_count(): return False
        best=None; minimum=len(cols)+1
        for i in bits(left):
            z=live&rows[i]
            if not z: return False
            d=z.bit_count()
            if d<minimum:
                best=z; minimum=d
                if d==1: break
        return any(visit(left^masks[j],live&~conflicts[j],depth+1) for j in bits(best))
    assert not visit((1<<len(ids))-1,(1<<len(cols))-1,0)
    assert dict(nodes)=={0:1,1:605,2:24444,3:34530,4:17990,5:264}
    print('No extension',dict(counts),'exhaustive nodes',dict(nodes))
if __name__=='__main__':
    base_pairs();search()
