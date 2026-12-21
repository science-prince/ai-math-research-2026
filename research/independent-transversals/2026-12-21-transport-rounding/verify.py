from itertools import product, permutations
from random import Random

def count(A,B,signed=False,clip=False):
    total=0
    for q in product(range(6),repeat=3):
        w=B[0][q[0]]*B[1][q[1]]*B[2][q[2]]
        if not w: continue
        S=q if signed else set(q)
        pp=1
        for row in A:
            x=sum(row)-sum(row[k] for k in S)
            pp*=max(0,x) if clip else x
        total+=w*pp
    return total

def cycle(A,d):
    adj=[[] for _ in range(9)]
    for i,row in enumerate(A):
        for j,x in enumerate(row):
            if x%d:
                adj[i].append(j+3)
                adj[j+3].append(i)
    def visit(u, path):
        for v in adj[u]:
            if v==path[0] and len(path)>=4: return path
            if v not in path:
                ret=visit(v,path+[v])
                if ret:return ret
    for i in range(3):
        c=visit(i,[i])
        if c:
            return [(min(u,v), max(u,v)-3, (-1)**k)
                    for k,(u,v) in enumerate(zip(c,c[1:]+c[:1]))]
    assert not any(adj)
    return None

def round_down(A,B,d):
    A=[r[:] for r in A]
    steps=0
    while (C:=cycle(A,d)):
        plus = min(d-A[r][c] if s>0 else A[r][c] for r,c,s in C)
        minus = min(A[r][c] if s>0 else d-A[r][c] for r,c,s in C)
        def move(t):
            J=[row[:] for row in A]
            for r,c,s in C: J[r][c]+=s*t
            return J
        X,Y=move(plus),move(-minus)
        v,x,y=count(A,B),count(X,B),count(Y,B)
        assert (plus+minus)*v >= minus*x+plus*y
        nxt=X if x<=y else Y
        assert min(x,y)<=v
        assert sum(a%d!=0 for r in nxt for a in r)<sum(a%d!=0 for r in A for a in r)
        assert [sum(r) for r in nxt]==[2*d]*3 and [sum(c) for c in zip(*nxt)]==[d]*6
        A=nxt
        steps+=1
    return A,steps

def draw(d,rng):
    flat=[i for i in range(3) for _ in range(2*d)]
    rng.shuffle(flat)
    return [[flat[j*d:(j+1)*d].count(i) for j in range(6)] for i in range(3)]

if __name__=='__main__':
    A=[[0,4,0,1,5,0],[0,0,1,4,0,5],[5,1,4,0,0,0]]
    B=[[1,5,0,0,0,4],[4,0,0,5,1,0],[0,0,5,0,4,1]]
    for L,R in [(A,B),(B,A)]:
        assert [count(L,R),count(L,R,True),count(L,R,True,True)]==[65000,23000,44600]
    A=[[9,9,0,1,1,0],[1,0,9,9,0,1],[0,1,1,0,9,9]]
    assert count(A,A)==8357696
    assert sum(A[i][j]*A[k][j] for j in range(6) for i in range(3) for k in range(3) if i!=k)==108
    rng=Random(122123); steps=0
    for k in range(600):
        d=rng.randint(2,10)
        A,B=draw(d,rng),draw(d,rng)
        X,s=round_down(A,B,d); Y,t=round_down(B,X,d)
        assert count(A,B)>=count(X,B)>=count(X,Y)>=2*d**6
        steps+=s+t
    # Exhaust all integral assignments on right modulo the left's permutable columns.
    L=[[int(j//2==i) for j in range(6)] for i in range(3)]
    hist={}
    for p in set(permutations([0,0,1,1,2,2])):
        R=[[int(u==i) for u in p] for i in range(3)]
        c=count(L,R)
        hist[c]=hist.get(c,0)+1
    assert hist=={2:48,4:36,8:6}
    print('Both signed fixtures: 65000, 23000, 44600; dense true: 8357696.')
    print(f'600 independent randomized two-shore replays, {steps} endpoint inequalities; integral multiplicities {hist}.')
