#!/usr/bin/env python3
from collections import Counter, deque
from fractions import Fraction as F

W61 = (1004229348, 1011342084, 1011989639, 1009393117, 1013289984, 1005554086, 1008548021, 1012441626, 1003388575, 1010495356, 1005508176, 1003156756, 1016711919, 1008915416, 1007627777, 1016061343, 1008915416, 1014103281, 1016061343, 1007758755, 1016711919, 1005142022, 1009022477, 1000000000, 1007082781, 1002112443, 1013278349, 1005508176, 1004224886, 1012629970, 1010678521, 1012629970, 1004355421, 1013278349, 1007265327, 1011153980, 1009210186, 1015418842, 1007632254, 1006346253, 1014769093, 1009856375)
W625 = (1034769795, 1096014704, 1101645234, 1078676065, 1113280854, 1045914226, 1070804723, 1105156992, 1027218846, 1088016837, 1044924351, 1025853376, 1142735833, 1073365986, 1062629856, 1136895288, 1073365986, 1118909930, 1136895288, 1064079363, 1142735833, 1042430955, 1075872972, 1000000000, 1059186990, 1017236351, 1112456062, 1044924351, 1034472703, 1106770278, 1089261489, 1106770278, 1035883801, 1112456062, 1060398661, 1094417096, 1077443509, 1131630746, 1062935034, 1052303238, 1125846959, 1082978634)
U61 = (997890901, 1003387460, 995109650)
U625 = (983024992, 1027186752, 961026672)
BASE = [(0,0,r) for r in range(5)]
SCALE = 10**9

def edges(s0, policy):
    h,s,r = s0
    low = [(h,s,1)] if h else [(1,0,2),(1,1,2)]
    for H,S,m in low:
        if S%2==0:
            yield (H-1,S//2,3*r%5),m,2,0
        elif r:
            yield (H-1,((3*S+1)//2)%(1<<(H-1)),(9*r+3)%5),m,2,1
        else:
            for T in range(S,8,1<<H):
                q=m*(1<<(3-H))
                if T in policy:
                    yield (2,((3*T+1)//2)%4,3),q,2,1
                else:
                    for v in range(5):
                        yield (3,(5*T)%8,v),5*q,5,0

def graph(policy):
    order=BASE.copy()
    seen=set(BASE)
    for s in order:
        for q,*_ in edges(s,policy):
            if q not in seen:
                order.append(q)
                seen.add(q)
    return order

def raw(x,policy):
    if x%2==0:return x//2,2,0
    if x%5==0 and x%8 not in policy:return x//5,5,0
    return (3*x+1)//2,2,1

def measure_edges(state,policy):
    h,s,r=state
    law=Counter()
    for x in range(200):
        if x%5!=r or x%(1<<h)!=s:continue
        y,f,a=raw(x,policy)
        h1= (3 if f==5 else 2) if x%10==5 else max(h,1)-1
        law[((h1,y%(1<<h1),y%5),f,a)]+=1
    m=sum(law.values())
    return {t:F(w,m) for t,w in law.items()}

def stationary(states,T):
    N=len(states)
    ind={s:i for i,s in enumerate(states)}
    P=[[F(0) for _ in states]for _ in states]
    for i,s in enumerate(states):
        for j,q,*_ in edges(s,T):P[i][ind[j]]+=F(1,q)
    def visit(reverse):
        seen={0}; stack=[0]
        while stack:
            i=stack.pop()
            for j in range(N):
                if j not in seen and (P[j][i] if reverse else P[i][j]):
                    seen.add(j);stack.append(j)
        return len(seen)
    assert visit(False)==visit(True)==N
    A=[[P[j][i]-(j==i) for j in range(N)]+[F(0)]for i in range(N)]
    A[-1]=[F(1)]*(N+1)
    for k in range(N):
        z=next(i for i in range(k,N) if A[i][k])
        A[z],A[k]=A[k],A[z];u=A[k][k]; A[k]=[v/u for v in A[k]]
        for i in range(N):
            if i!=k and (u:=A[i][k]):
                A[i]=[x-u*y for x,y in zip(A[i],A[k])]
    v=[r[-1]for r in A]
    assert min(v)>0 and sum(v)==1
    assert [sum(v[i]*P[i][j]for i in range(N))for j in range(N)]==v
    O=sum(v[i]*F(a,q)for i,s in enumerate(states)for _,q,f,a in edges(s,T))
    D=sum(v[i]*F(f==5,q)for i,s in enumerate(states)for _,q,f,a in edges(s,T))
    return v,O,D

def logbounds(x,m=56):
    x=F(x)
    if x<1:
        a,b=logbounds(1/x,m);return -b,-a
    u=(x-1)/(x+1)
    z=sum(2*u**(2*j+1)/(2*j+1) for j in range(m))
    return z,z+2*u**(2*m+1)/((2*m+1)*(1-u*u))

def validate_weights(V,U,M,j,k,states):
    # Round each of 2^-k/M, 3^j/M * 2^-k/M, 5^-k/M upwards.
    for u,f,a in zip(U,(2,2,5),(0,1,0)):
        # Use certified log intervals and a separate direct exact power test.
        assert M*logbounds(F(u,SCALE))[0]+k*logbounds(f)[0]-a*j*logbounds(3)[1]>0
        assert pow(u,M)*pow(f,k)>pow(SCALE,M)*pow(3,a*j)
    ind={s:i for i,s in enumerate(states)}
    margins=[]
    for i,s in enumerate(states):
        r=sum(((40//q)*V[ind[z]]*U[{(2,0):0,(2,1):1,(5,0):2}[f,a]])
              for z,q,f,a in edges(s,{3}))
        assert 40*SCALE*V[i]>r
        margins.append(40*SCALE*V[i]-r)
    return min(margins),sum(V[:5]),min(V),max(V)

def literal_tree(depth,policy):
    state=Counter({(s,1,0):F(1,5) for s in BASE})
    for _ in range(depth):
        new=Counter()
        for (s,C,J),p in state.items():
            for s1,q,f,a in edges(s,policy):
                new[s1,C*f,J+a]+=p/q
        state=new
    M=5**(depth+1)*2**(depth+3)
    obs=Counter()
    for n in range(M):
        h=0; y=n; C=1; J=0
        for _ in range(depth):
            h=(3 if y%8 not in policy else 2) if y%10==5 else max(h,1)-1
            y,f,a=raw(y,policy);C*=f;J+=a
        obs[(h,y%(1<<h),y%5),C,J]+=1
    assert state=={k:F(v,M)for k,v in obs.items()}
    return M, len(state)

def literal_intervals(policy):
    rows=[]
    for L in [6,9,12,15,18]:
        X=1<<L; out61=0;out625=0
        T61=1<<(61*L);T625=1<<(5*L)
        for n in range(X,2*X):
            C=1;y=n;m=n
            while C<X:
                if y%2==0:y//=2;f=2
                elif y%5==0 and y%8 not in policy:y//=5;f=5
                else:y=(3*y+1)//2;f=2
                C*=f;m=min(m,y)
            out61+=(m**100>T61);out625+=(m**8>T625)
        rows.append((L,X,out61,out625))
    return rows

if __name__=='__main__':
    L2=logbounds(2);L3=logbounds(3);L5=logbounds(5)
    estimates=[]; checks=0
    for mask in range(16):
        T={2*i+1 for i in range(4)if mask>>i&1}
        S=graph(T)
        for s in S:
            generated=Counter()
            for r,q,f,a in edges(s,T):generated[r,f,a]+=F(1,q)
            assert dict(generated)==measure_edges(s,T)
            checks+=1
        v,o,d=stationary(S,T)
        lo=o*L3[0]/((1-d)*L2[1]+d*L5[1]); hi=o*L3[1]/((1-d)*L2[0]+d*L5[0])
        estimates.append((lo,hi))
        if mask==2:
            assert (len(S),o,d)==(42,F(141,328),F(15,164))
            assert F(60784698,10**8)<lo<hi<F(60784699,10**8)
            print("Selected stationary integer weights:",[int(1640*x)for x in v])
        print("Policy:",mask,len(S),o,d,lo.numerator*10**9//lo.denominator)
    assert all(estimates[2][1]<e[0] for i,e in enumerate(estimates)if i!=2)
    assert F(62995729,10**8)<estimates[0][0]<estimates[0][1]<F(62995730,10**8)
    print("Independent local CRT transition histograms:",checks)
    S=graph({3})
    print("Exact moments 61/100 (scaled margin, roots, min, max):",validate_weights(W61,U61,500000,2500,1523,S))
    print("Exact moments 5/8 (scaled margin, roots, min, max):",validate_weights(W625,U625,10000,400,247,S))
    print("Independent depth-three direct CRT histograms:",[literal_tree(3,{2*i+1 for i in range(4)if mask>>i&1}) for mask in range(16)])
    print("Selected depth-four direct CRT histogram:",literal_tree(4,{3}))
    print("Literal shells (L, size, fails X^(61/100), fails X^(5/8)):",literal_intervals({3}))
    print("All comparisons passed.")
