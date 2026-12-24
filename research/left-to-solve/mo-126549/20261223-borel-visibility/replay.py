from fractions import Fraction as F
from itertools import permutations, product
from random import Random

rng = Random(126549)

def cap(rows, jmask):
    return sum(w for mask,w in rows if mask & jmask)

def counts(n, total):
    if n==1:
        yield (total,)
        return
    for i in range(total+1):
        for x in counts(n-1,total-i):
            yield (i,)+x

def facevals(n, p):
    for a in range(1<<n):
        yield sum(p[i] for i in range(n) if a>>i&1)

def tensor(n, rows):
    out={(0,)*n}
    for s,w in rows:
        opts=tuple(i for i in range(n) if s>>i&1)
        for _ in range(w):
            out={p[:i]+(p[i]+1,)+p[i+1:] for p in out for i in opts}
    return out

def greedy(n, rows, order):
    out=[0]*n
    for mask,w in rows:
        i=next(i for i in order if mask>>i&1)
        out[i]+=w
    return tuple(out)

def flow_feasible(n, rows, p):
    # Integral max flow, not subset enumeration or priority order.
    m=len(rows); N=2+m+n; s=N-2; t=N-1
    wsum=sum(p); a=[[0]*N for _ in range(N)]
    for k,(mask,w) in enumerate(rows):
        a[s][k]=w
        for i in range(n):
            if mask>>i&1:
                a[k][m+i]=wsum
    for i,v in enumerate(p):
        a[m+i][t]=v
    total=0
    while True:
        q=[s]; pr={s:s}
        for x in q:
            for y,d in enumerate(a[x]):
                if d>0 and y not in pr:
                    pr[y]=x; q.append(y)
        if t not in pr:
            return total==wsum
        path=[]; y=t
        while y!=s:
            x=pr[y]; path.append((x,y)); y=x
        d=min(a[x][y] for x,y in path)
        for x,y in path:
            a[x][y]-=d; a[y][x]+=d
        total+=d

g=h=b=f=0
for n in range(2,6):
    for _ in range(42):
        rows=tuple((rng.randrange(1,1<<n),rng.randrange(1,3))
                   for _ in range(rng.randrange(2,6)))
        total=sum(w for s,w in rows)
        r=[cap(rows,a) for a in range(1<<n)]
        alloc=tensor(n, rows)
        for p in counts(n,total):
            ok=all(v<=R for v,R in zip(facevals(n,p),r))
            assert ok==(p in alloc)
            h+=1
            if rng.randrange(9)==0:
                assert flow_feasible(n,rows,p)==ok
                f+=1
        for a in range(1<<n):
            for c in range(1<<n):
                assert r[a]+r[c]>=r[a|c]+r[a&c]
                b+=1
        orderlist=list(permutations(range(n)))
        for order in orderlist:
            p=greedy(n,rows,order)
            assert p in alloc
            a=0
            for i in order:
                a|=1<<i
                assert sum(p[j] for j in range(n) if a>>j&1)==r[a]
                g+=1
        for _ in range(3):
            score=[rng.randrange(-10,11) for _ in range(n)]
            order=sorted(range(n),key=lambda i:(-score[i],i))
            p=greedy(n,rows,order)
            assert sum(x*y for x,y in zip(score,p)) == max(
                sum(x*y for x,y in zip(score,q)) for q in alloc)
print('integer Hall allocation fixtures',h,'max-flow checks',f,
      'submodular pairs',b,'saturated chain prefixes',g)

# Borel-cell piecewise interval fixtures. Distinct pieces may share labels.
def visible(pieces,beta,x):
    return sum(1<<i for i in set(i for a,b,i in pieces
                 if max(a,x)<min(b,beta*x)))

cases=segments=knots=0
for _ in range(120):
    n=rng.randrange(2,6); beta=F(rng.randrange(2,9),rng.randrange(1,2))
    xs=[F(rng.randrange(1,16),8) for _ in range(5)]
    weights=[rng.randrange(1,8) for _ in xs]
    W=sum(weights)
    cells=[F(k,4) for k in range(81)]
    labs=[rng.randrange(n) for _ in cells[:-1]]
    pieces=list(zip(cells,cells[1:],labs))
    assert max(xs)*beta<=cells[-1]
    rows=[(visible(pieces,beta,x),w) for x,w in zip(xs,weights)]
    order=list(range(n)); rng.shuffle(order)
    p=greedy(n,rows,order)
    components=[]
    for x,(mask,w) in zip(xs,rows):
        color=next(i for i in order if mask>>i&1)
        intervals=[(max(a,x),min(b,beta*x)) for a,b,i in pieces
                   if i==color and max(a,x)<min(b,beta*x)]
        length=sum(b-a for a,b in intervals)
        components.extend((a,b,color,F(w,W)/length) for a,b in intervals)
    assert tuple(sum(c*(b-a) for a,b,i,c in components if i==j)
                 for j in range(n)) == tuple(F(v,W) for v in p)
    # Verify the actual density CDF by exact breakpoint comparison.
    breaks=sorted(set(xs+[beta*x for x in xs]+
                      [y for a,b,_,c in components for y in (a,b)]))
    for y in breaks+[(a+b)/2 for a,b in zip(breaks,breaks[1:])]:
        G=sum(c*max(F(0),min(b,y)-a) for a,b,_,c in components)
        assert F(sum(w for x,w in zip(xs,weights) if beta*x<=y),W)<=G
        assert G<=F(sum(w for x,w in zip(xs,weights) if x<=y),W)
        knots+=1
    cases+=1; segments+=len(components)
print('rational wedge cases',cases,'density pieces',segments,
      'exact CDF probes',knots)

# Exact finite cut stages of the positive-measure empty-interior witness.
I=[(F(2),F(3))]
for j in range(1,13):
    loss=F(1,4**j)
    J=[]
    for a,b in I:
        center=(a+b)/2
        J.extend(((a,center-loss/2),(center+loss/2,b)))
    I=J
    assert sum(b-a for a,b in I)==F(1,2)+F(1,2**(j+1))
    assert max(b-a for a,b in I)<F(1,2**j)
print('fat Cantor finite exact stages 12 remaining intervals',len(I))
