from math import gcd, isqrt
import sys
N = int(sys.argv[1]) if len(sys.argv)>1 else 3000

# Every first-octant integer point on radius h.
arc = [[(h,0)] for h in range(N+1)]
for m in range(2,isqrt(N)+1):
    for n in range(1,m):
        h=m*m+n*n
        if h>N: break
        if (m-n)%2==0 or gcd(m,n)>1: continue
        v,w=sorted((m*m-n*n,2*m*n),reverse=True)
        for H in range(h,N+1,h):
            k=H//h
            arc[H].append((k*v,k*w))
assert all(len(xs)==len(set(xs)) for xs in arc)

def geometry(e,b,u,v,M,good):
    E=e*e
    if u>E or v>E or u+v<2*b*b: return None
    B=b*b
    A,C,D=B+E-u,B+E-v,B+2*E-u-v
    if not (good[A%M] and good[C%M] and good[D%M]): return None
    a,c,d=isqrt(A),isqrt(C),isqrt(D)
    if (a*a,c*c,d*d)!=(A,C,D): return None
    if min(a,b,c,d)==0 or not (abs(a-b)<e<a+b and abs(c-d)<e<c+d): return None
    return a,b,c,d,e

M=64*63*65
good=bytearray(M)
for i in range(M): good[i*i%M]=1

def products(e,b):
    for a,c in arc[e]:
        for s,t in arc[b]:
            x,y=2*(a*s-c*t),2*(a*t+c*s)
            yield abs(x),abs(y)
            if c and t:
                x,y=2*(a*s+c*t),2*(c*s-a*t)
                yield abs(x),abs(y)

pairs=0
tested=0
found=[]
# Optional step=12 uses Lean's natMod12; step=1 is a gate-free replay. Neither assumes primitiveness.
step=12 if len(sys.argv)>2 and sys.argv[2]=='12' else 1
for e in range(step,N+1,step):
    E=e*e
    for b in range(1,isqrt(E//2)+1):
        pairs+=1
        for x,y in products(e,b):
            for u,v in ((x,y),(y,x)) if x!=y else ((x,y),):
                for a in (u,-u) if u else (0,):
                    for c in (v,-v) if v else (0,):
                        if a>E or c>E or a+c<2*b*b: continue
                        tested+=1
                        if (w:=geometry(e,b,a,c,M,good)) is not None:
                            found.append(w)
    if e % 3000 == 0 or e==N:
        print(f"e<={e}: e,b pairs={pairs}; retained orientations={tested}; hits={len(found)}",flush=True)
print(f"oriented first-octant entry counts: total {sum(map(len,arc))}; max row {max(map(len,arc))}",flush=True)
assert not found, found
