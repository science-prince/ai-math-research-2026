#!/usr/bin/env python3
# Supplement: exact Q7 witness beyond every orientation of the single-cube test.
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
spec=spec_from_file_location('audit_port_folding',Path(__file__).with_name('audit-port-folding.py'))
base=module_from_spec(spec)
spec.loader.exec_module(base)
import sys
sys.modules['audit_port_folding']=base
from audit_port_folding import (edge, pc, chain, matched, pairing_complement,
                               cycle_order, verify, layer, max_matching)

def slides(origin, moves, M):
    q=16; p=origin
    for j in moves:
        M.remove(edge(p,p^q)); p^=q
        M.add(edge(p,p^j)); p^=j
    M.remove(edge(p,p^q))
    return p^q

def swap(M,q,j,x):
    S={edge(x,x^q),edge(x^j,x^j^q)}
    T={edge(x,x^j),edge(x^q,x^q^j)}
    assert S<=M and not T&M
    M.difference_update(S); M.update(T)

def build():
    y={0,14,33,55}
    A0=layer(5,16); A1={edge(a+32,b+32) for a,b in layer(5,16)}
    B0={edge(a+64,b+64) for a,b in layer(5,16)}
    B1={edge(a+96,b+96) for a,b in layer(5,16)}
    assert slides(0,[2,4,8],A0)==14
    assert slides(3,[4,2,8,1],A0)==28
    assert slides(33,[2,4],A1)==55
    assert slides(64,[2,4,8],B0)==78
    assert slides(97,[2,4],B1)==119
    M=A0|A1|B0|B1|{edge(x,x^64) for x in y}
    for w in [5,10]:
        swap(M,16,32,64+w)
    return M,y

def tokens(E):
    return {(a^b,j,int(bool(a&j))) for a,b in E for j in (1,2,4,8,16,32) if j!=a^b}

def support_densify(M):
    q=16
    target={(k,j,s) for k in (1,2,4,8,16,32,64)
            for j in (1,2,4,8,16,32) if j!=k for s in (0,1)}
    needed=target-tokens(M)
    C=[]
    for block in (0,32,64,96):
        for x in range(block,block+16):
            for j in (1,2,4,8):
                if x&j: continue
                S={edge(x,x^q),edge(x^j,x^j^q)}
                if not S<=M: continue
                K=tokens({edge(x,x^j),edge(x^q,x^q^j)})&needed
                if K:C.append((K,S,x,j))
    nodes=0
    def solve(left,U):
        nonlocal nodes
        nodes+=1
        if not left:return []
        avail=[(a,b,x,j) for a,b,x,j in C if not U&b]
        w=min(sorted(left),key=lambda z:sum(z in a for a,b,x,j in avail))
        for a,b,x,j in avail:
            if w not in a:continue
            R=solve(left-a,U|b)
            if R is not None:
                return [(x,j)]+R
    S=solve(needed,set())
    assert S is not None
    for x,k in S: swap(M,q,k,x)
    assert target<=tokens(M)
    return S,nodes

def path_in_5(block,M,s,t):
    V=set(range(block,block+32))
    N={u:tuple(sorted(u^j for j in (1,2,4,8,16))) for u in V}
    mate={u:v for a,b in M for u,v in ((a,b),(b,a))}
    assert not {s,t}&set(mate)
    count=0
    def run(u,last,left,P):
        nonlocal count
        count+=1
        if not left: return P if u==t else None
        if u==t: return
        cand=[mate[u]] if u in mate and mate[u]!=last else N[u]
        for z in cand:
            if z in left and (z!=t or len(left)==1):
                R=run(z,u,left-{z},P+[z])
                if R is not None:return R
    P=run(s,None,V-{s},[s])
    assert P is not None and M<=chain(P)
    return P,count

def main():
    M,Y=build(); S,ns=support_densify(M)
    A0={e for e in M if e[1]<32}
    A1={e for e in M if 32<=e[0] and e[1]<64}
    B={e for e in M if e[0]>=64}
    P,c=path_in_5(0,A0,0,14); Q,e=path_in_5(32,A1,33,55)
    K={edge(P[0]+64,P[-1]+64),edge(Q[0]+64,Q[-1]+64)}
    assert matched(B|K)==set(range(64,128))
    N=pairing_complement(B|K,[1,2,4,8,16,32])
    CB=cycle_order(range(64,128),B|K|N)
    dirs={(w[0]+64,w[-1]+64):w for p in [P,Q] for w in [p,p[::-1]]}
    C=[]
    for a,b in zip(CB,CB[1:]+CB[:1]):
        C.append(a)
        if (a,b) in dirs: C.extend(dirs[a,b])
    verify(7,M,C)
    H=set(range(128))-matched(M)
    assert H=={3,28} and pc(3^28)==5
    # Independent brute evaluation of the original sufficient condition
    # on all cuts and both orientations, including its empty-port clause.
    out=[]
    for j in (1,2,4,8,16,32,64):
        for b in (0,1):
            W={x for x in range(128) if bool(x&j)==bool(b)}
            IA={e for e in M if e[0] in W and e[1] in W}
            IB={e for e in M if e[0] not in W and e[1] not in W}
            U={x for x in W if x^j not in matched(IB)}
            O=U&matched(IA); ds={u^v for u,v in IA}
            if len(ds)>5: result='6 internal directions in A'
            elif not U: result='PASS empty'
            elif len(O)>1: result='multiple occupied ports'
            else:
                clear=U-O; J=max_matching(clear,[i for i in (1,2,4,8,16,32,64) if i!=j])
                result='not enough J even without a direction cap' if J<len(U)//2-1 else 'UNRESOLVED'
            assert not result.startswith(('PASS','UNRESOLVED'))
            out.append((j,b,len(U),len(O),len(ds),result))
    print('additional flip pairs (first vertex, added direction)',S,'cover nodes',ns)
    print('Y',sorted(Y),'induced edges',sum(pc(a^b)==1 for a in Y for b in Y if a<b))
    print('A path search nodes',c,e)
    print('nonadjacent holes',sorted(H),'distance',pc(3^28))
    print('direction multiplicities',sorted((k,sum(a^b==k for a,b in M)) for k in {a^b for a,b in M}))
    print('all 14 oriented cuts fail old criterion:',out)
    print('M',sorted(M))
    print('A0 path',P)
    print('A1 path',Q)
    print('full Hamilton cycle',C)
    print('PASS')

if __name__=='__main__': main()
