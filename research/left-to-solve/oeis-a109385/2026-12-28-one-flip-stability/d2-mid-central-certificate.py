from math import comb

def stage(m):
    W=[[comb(m,b)*comb(b,a) if a<=b else 0 for b in range(m+1)] for a in range(m+1)]
    D=[0]*(m+1)
    for b in range(m+1):
        D[b]=max(D[b-1] if b else 0,max(W[a][b]+(D[a-2] if a>=2 else 0) for a in range(b+1)))
    return W,D

st={m:stage(m) for m in range(29,123)}

for m in range(29,120):
    c=(m+1)//2
    W,D=st[m]
    S=st[m+2][1][-1]
    gap=S-8*D[-1]
    tails=D[c-1]+D[m-c-1]
    assert gap>tails,(m,gap,tails)
    U=[[W[a][m-z]+(D[a-2] if a>=2 else 0)+(D[z-2] if z>=2 else 0)
           for z in range(m-c+1)] for a in range(c+1)]
    gmax=0
    gArg=None
    tested=0
    bal=0
    for A in range(2,c+1):
        for z in range(2,m-c+1):
            if U[A][z]<gap:continue
            for a in range(A-1):
                if U[a][z]<gap:continue
                for Z in range(z-1):
                    if U[A][Z]<gap:continue
                    middle=0
                    midArg=None
                    for u in range(a+1,A):
                        if U[u][z]<gap:continue
                        for v in range(Z+1,z):
                            if min(U[u][v],U[A][v])<gap:continue
                            candidate=U[u][v]+U[u][z]+U[A][v]
                            if candidate>middle:
                                middle=candidate
                                midArg=(u,v)
                    if midArg is None:continue
                    tested+=1
                    joint=(A,m+2-A-z,z)
                    balanced=(A-a==2 and z-Z==2 and max(joint)-min(joint)<=1)
                    if balanced:
                        bal+=1
                        continue
                    candidate=U[a][z]+U[A][Z]+U[A][z]+2*middle
                    if candidate>gmax:
                        gmax=candidate
                        gArg=(a,z,A,Z,midArg)
    assert gmax < S, (m,gmax,S,gArg)
    print('central',m,'eligible_extremes',tested,'balanced',bal,'exact_positive_gap',S-gmax,'max_unbalanced_shape',gArg)
