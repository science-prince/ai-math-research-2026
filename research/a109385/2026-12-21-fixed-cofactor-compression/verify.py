from itertools import product
from math import comb
from random import Random

def faces(d):
    M=(1<<d)-1
    return [(lo,hi) for lo in range(M+1) for hi in range(M+1) if lo & ~hi == 0]

def upper(d,lo,hi):
    return [(lo^(1<<i),hi) for i in range(d) if (lo>>i)&1] + [(lo,hi^(1<<i)) for i in range(d) if not (hi>>i)&1]

def inc_pairs(d):
    return [(u,u|1<<i) for u in range(1<<d) for i in range(d) if not (u>>i)&1]

def match_square():
    P=faces(2)
    F={f:[u for u in range(4) if f[0]&~u==0 and u&~f[1]==0] for f in P}
    upp={f:upper(2,*f) for f in P}
    tested=accepted=ties=0
    for a in product(range(4),repeat=4):
      left={f:max(a[u] for u in F[f]) for f in P}
      for b in product(range(4),repeat=4):
        tested+=1
        right={f:min(b[u] for u in F[f]) for f in P}
        if all(all((left[f],right[f])!=(left[t],right[t]) for t in upp[f]) for f in P):
          accepted+=1
          ties+= len(set(a))<4 or len(set(b))<4
          for bit in (1,2):
            u0=0; u1=3^bit
            delta=lambda u,r:r[u|bit]-r[u]
            hs=[delta(u0,a),delta(u1,a),delta(u0,b),delta(u1,b)]
            assert all(x>0 for x in hs) or all(x<0 for x in hs)
    print("orientation-square interval tuples",tested,"all faces admitted",accepted,"with endpoint ties",ties)

def energy(x,y,z): return x*x+y*y+z*z
def min_energy(n):
    k,r=divmod(n,3)
    return 3*k*k+2*k*r+r

def check_energy():
    rng=Random(75031)
    tests=0
    for d in range(1,8):
      P=faces(d); J=len(P)
      for trial in range(28):
        f=[31+rng.randrange(4) for _ in range(1<<d)]
        g=[71+rng.randrange(4) for _ in range(1<<d)]
        if trial==0:
          m=87+d
          k=(m+d)//3
          f=[k-d]*(1<<d); g=[2*k-d]*(1<<d)
        else: m=105+trial%3
        for source,target in inc_pairs(d):
          f[target]=max(f[target],f[source]);g[target]=max(g[target],g[source])
        ordinary=total=ft=fs=gt=gs=ff=gg=0
        for u,v in P:
          s,t=u.bit_count(),v.bit_count()
          F,G=f[v],g[u]
          actual=(F+t,G+s-F-t,m-G-s)
          full=(F+d,G-F,m-G)
          assert min(actual+full)>=0
          ordinary+=energy(*actual);total+=energy(*full)
          ft+=F*t;fs+=F*s;gt+=G*t;gs+=G*s;ff+=F;gg+=G
        cov_F=3*ft-2*d*ff;cov_G=3*gs-d*gg
        assert 2*fs==ft and 2*gt==d*gg+gs
        assert 3*(ordinary-total-cov_F-cov_G)==J*(2*d-d*d-2*m*d)
        assert (cov_F==0)==(len(set(f))==1)
        assert (cov_G==0)==(len(set(g))==1)
        assert 3*ordinary>=3*J*min_energy(m+d)+J*(2*d-d*d-2*m*d)
        tests+=1
    print("exact integer face-energy and conditioning layouts",tests)

def coefficients_rank(d,B,m,X):
    C=lambda n,k:comb(n,k) if 0<=k<=n else 0
    term=[0]*(d+1)
    for u,v in faces(d):
        r,j=u.bit_count(),v.bit_count()
        term[j]+=C(B-j,X[u]-r)
    res=[term[j]*C(m,B-j) for j in range(d+1)]
    expect=[C(d,j)*C(m,B-j)*C(B,B//2) for j in range(d+1)]
    for x,y in zip(res,expect):assert x<=y
    balanced=all(x==X[0] for x in X) and X[0] in (B//2,(B+1)//2)
    assert (res[-1]==expect[-1])==balanced
    phi=sum(C(m,X[u]-u.bit_count())*C(m+d-X[u],B-X[u]) for u in range(1<<d))
    assert sum(res)==phi
    return balanced

def all_antitone(d,low,high):
    q=[0]*(1<<d)
    def dfs(v):
        if v==len(q):
            yield tuple(q)
        else:
            hi=min((q[v^1<<i] for i in range(d) if (v>>i)&1),default=high)
            for val in range(low,hi+1):
                q[v]=val
                yield from dfs(v+1)
    yield from dfs(0)

def check_rank():
    tests=ties=0
    for d in range(1,4):
      for B in range(2*d+4,2*d+13):
        for X in all_antitone(d,B//2-1,B//2+2):
          ties+=coefficients_rank(d,B,3*B+5,X)
          tests+=1
    print("exact capped rankwise profiles",tests,"unique constant/half equality profiles",ties)
    tests=0
    for d in range(1,8):
      for B in range(2*d+2,2*d+9):
        for j in range(d+1):
          def C(n,k):return comb(n,k) if 0<=k<=n else 0
          for x in range(-1,B):
            diffs=[C(B-j,x+1-h)-C(B-j,x-h) for h in range(j+1)]
            assert not any(z>0 and w<0 for i,z in enumerate(diffs) for w in diffs[i+1:])
            s=sum(C(d,h)*C(d-h,j-h)*z for h,z in enumerate(diffs))
            assert s==C(d,j)*(C(B,x+1)-C(B,x))
            tests+=1
    print("rank increment rows incl zero-binomial boundaries",tests)

def small_prefix(d,B):
    P=faces(d); I={f:i for i,f in enumerate(P)}
    above=[tuple(I[g] for g in upper(d,*f)) for f in P]
    cells=[tuple(u for u in range(1<<d) if f[0]&~u==0 and u&~f[1]==0) for f in P]
    end_table=[]
    scale=(3**d+1)*(2**B)+1
    powers=[scale**i for i in range(B+1)]
    for w in range(1<<(B+1)):
        p=[]
        for a in range(B+1):
          if (w>>a)&1 and (a==0 or not (w>>(a-1))&1):
            b=a
            while ((w>>(b+1))&1):b+=1
            z=((1<<(b-a+1))-1)<<a
            p.append((z,powers[b]*comb(b,a)))
        end_table.append(tuple(p))
    def code(rows):
        masks=list()
        for xs in cells:
            val=rows[xs[0]]
            for t in xs[1:]:val&=rows[t]
            masks.append(val)
        answer=0
        for i,val in enumerate(masks):
            supers=tuple(masks[j] for j in above[i])
            for z,score in end_table[val]:
                if all(w&z!=z for w in supers):
                    answer+=score
        return answer
    ranks=tuple(x.bit_count() for x in range(1<<d))
    sym=max(code(tuple(s>>r for r in ranks)) for s in range(1<<(B+1)))
    choices=tuple(range(1<<max(B+1-r,0)) for r in ranks)
    actual=seen=0
    for rows in product(*choices):
      s=code(rows)
      actual=max(s,actual)
      seen+=1
    assert actual==sym
    q=[]
    while actual:q.append(actual%scale);actual//=scale
    print("small d/B lexicographic exhaustive",d,B,seen,"coefficients low first",q or [0])

def main():
    match_square();check_energy();check_rank()
    for B in range(4):
      small_prefix(3,B)

if __name__=="__main__":main()
