"""Independent literal controls for the 6+7 arbitrary reversal proof."""
from pathlib import Path
from itertools import combinations, permutations
from fractions import Fraction
from math import comb, factorial, gcd
from collections import Counter
import json, re
P7=list(combinations(range(7),2))
P6=list(combinations(range(6),2))
ORD=lambda a,b:(a,b) if a<b else (b,a)
RC=json.load(open('cut13-cross-fixtures.json'))
L=[z for z in RC.values() if z['a']==6]

def transitive(t,M):
    u,v,w=t
    return not ((M(u,v) and M(v,w) and M(w,u)) or (M(u,w) and M(w,v) and M(v,u)))

def triangle(code):
    return (code//169,code//13%13,code%13)

def all_pairs(t):
    return {ORD(u,v) for u,v in combinations(t,2)}

def cert_cases():
    Z=Path('cut13-flip-all8-witness.actual.log').read_text().splitlines()
    used=0;seen=set()
    for l in Z:
        if not l.startswith('literal_old '):continue
        fields=list(map(int,l.split()[1:])); assert len(fields)==35
        h,q,*_=fields; R=fields[2:8]
        spec={ORD(i,j):dir for dir,(i,j,_) in enumerate(L[h]['B_leave_with_apex_A'])}
        old={triangle(x) for x in fields[8:13]}; packed=[triangle(x) for x in fields[13:]]
        e=[e for t in old for e in all_pairs(t)]
        assert len(old)==5 and len(e)==len(set(e))==15
        assert set(e)=={(i+6,j+6) for i,j in P7 if (i,j) not in spec}
        def direction(a,b):
            if a>b:return not direction(b,a)
            if a<6<=b:return not (R[a]>>(b-6)&1)
            if b<6:return bool(q>>P6.index((a,b))&1)
            return bool(q>>(15+spec[a-6,b-6])&1)
        seen_e=set()
        for t in packed:
            J=all_pairs(t);assert len(J)==3 and not (J&seen_e)
            seen_e|=J
            obscured=[(i,j) for i,j in J if i>=6 and (i-6,j-6) not in spec]
            if obscured:
                if min(t)>=6:assert t in old
                else:
                    assert len(obscured)==1
                    i,j=obscured[0]
                    assert direction(min(t),i)==direction(min(t),j)
            else:
                assert transitive(t,direction)
        assert len(seen_e)==66
        used+=1;seen.add((h,q,tuple(R)))
    assert used==32 and len(seen)==16,(used,len(seen))
    return used,len(seen)

def rooted():
    Z=json.load(open('rooted7-inleave-fixtures.json'))
    codes=set()
    def odd_parts(n,p=1):
        if not n:yield []
        else:
            for i in range(p,n+1,2):
                for t in odd_parts(n-i,i):yield [i]+t
    burnt=Fraction(0)
    for q in odd_parts(7):
        c=1
        for k,m in Counter(q).items():c*=k**m*factorial(m)
        e=sum((j-1)//2 for j in q)+sum(gcd(i,j)for i,j in combinations(q,2))
        burnt+=Fraction(2**e,c)
    assert burnt==456==len(Z)
    for code,w,rs in Z:
        assert code not in codes;codes.add(code)
        a={e:bool(code>>i&1) for i,e in enumerate(P7)}
        for root,profile in enumerate(w):
            assert len(profile)==15
            tt=[tuple(map(int,profile[i:i+3])) for i in (0,3,6,9,12)]
            def arrow(u,v):return a[u,v] if u<v else not a[v,u]
            e=set()
            for t in tt:
                T=all_pairs(t)
                assert len(T)==3 and not(T&e) and transitive(t,arrow)
                e|=T
            got=sum(root in q and not arrow(root,q[1] if q[0]==root else q[0]) for q in (set(P7)-e))
            assert got==rs[root]<=1
    return len(codes)*7

def star():
    Z=json.load(open('cut13-singleton-star-fixtures.json'))
    for k,z in Z.items():
        a,b=z['a'],z['b'];assert (a,b)==(5,7)
        c=set()
        def use(i,j):
            assert 0<=i<=5 and 0<=j<7 and (i,j) not in c;c.add((i,j))
        x,y=z['A_internal_with_apex_B'],z['B_leave_with_apex_A']
        A={ORD(u,v) for u,v,w in x}
        B={ORD(u,v) for u,v,w in y}
        assert len(x)==10==len(A) and len(y)==8==len(B) and len(z['full_leaveB'])==9
        assert B=={ORD(*e) for e in z['leaveB']} and B<={ORD(*e) for e in z['full_leaveB']}
        for i,j,k in x:use(i,k);use(j,k);assert i<5 and j<5
        for i,j,k in y:use(k,i);use(k,j)
    assert len(Z)==3
    return len(Z)

def census():
    out=[0]*9
    dp=[[0]*9 for _ in range(7)];dp[0][0]=1
    for k in range(1,8):
        for _ in range(comb(7,k)):
            for r in range(1,7):
                for n in range(k,9):
                    dp[r][n]+=dp[r-1][n-k]
    for n in range(9):
        out[n]=sum(row[n] for row in dp)
    assert out==[1,7,49,266,1309,5824,24157,92317,325255]
    return out

def old_tilings():
    n=[]
    for t in L:
        left=set(P7)-{ORD(*e) for e in t['leaveB']}
        tri=[all_pairs(e) for e in combinations(range(7),3) if all_pairs(e)<=left]
        n.append(sum(len(set().union(*C))==15 for C in combinations(tri,5)))
    assert n==[1,0,2]
    return n

def expectations():
    R=[]
    for l in Path('cut13-flip-all8-cases.actual.log').read_text().splitlines():
        if l.startswith('case '):R.append(tuple(map(int,l.split()[1:])))
    assert len(R)==48374
    p=list(permutations(range(6))); count=0
    for st in range(0,len(R),1319):
        typ,w,*rows=R[st];L0=L[typ]
        by=L0['B_leave_with_apex_A'];ax=L0['A_internal_with_apex_B']
        indeg=[sum(i==b or j==b for i,j,k in by) for b in range(7)]
        ori=((7219947+83187*st)^(st*31))&((1<<21)-1)
        E=0
        for i,j in P6:
            bit=P6.index((i,j))
            x,y=(i,j) if ori>>bit&1 else (j,i)
            E+=sum(6-indeg[b] for b in range(7) if (rows[x]&~rows[y])>>b&1)
        for idx,(i,j,_) in enumerate(by):
            i,j=ORD(i,j)
            u,v=(i,j) if ori>>(15+idx)&1 else (j,i)
            E+=5*sum(bool(row>>v&1 and not row>>u&1) for row in rows)
        bpos={ORD(u,v):j for j,(u,v,_) in enumerate(by)}
        apos={e:j for j,e in enumerate(P6)}
        def arrow(x,y):
            if y<x:return not arrow(y,x)
            if x<6<=y:return not bool(rows[x]>>(y-6)&1)
            if y<6:return bool(ori>>apos[x,y]&1)
            return bool(ori>>(15+bpos[x-6,y-6])&1)
        direct=0
        for a in p:
            for i,j,b in ax:direct+=not transitive((a[i],a[j],b+6),arrow)
            for u,v,i in by:direct+=not transitive((u+6,v+6,a[i]),arrow)
        assert 30*direct==720*E
        count+=1
    return count, 720*count

print("independent reversal profile counts",census(),"total",sum(census()))
print("old-core decomposition counts",old_tilings())
print("rooted 7-vertex literal witness controls",rooted())
print("star literal fixtures",star())
print("literal old-arc repair witnesses and distinct orientations",cert_cases())
print("expectation controls and literal permutation trials",expectations())
