#!/usr/bin/env python3
"""Independent N87 certificate checker: standard Python only; no LP solver or SciPy."""
from base64 import decodebytes
import hashlib
from itertools import combinations
import json
from math import factorial,gcd,prod
from pathlib import Path
import sys
from zlib import decompress

def partitions(k,last=1):
    if k==0:
        yield ()
    for j in range(last,k+1,2):
        for p in partitions(k-j,j):
            yield (j,)+p

def burnside(n):
    total=0
    for p in partitions(n):
        perm=factorial(n)//prod(j**p.count(j)*factorial(p.count(j)) for j in set(p))
        pair_orbits=sum((j-1)//2 for j in p)+sum(gcd(j,k) for j,k in combinations(p,2))
        total+=perm*(1<<pair_orbits)
    assert total%factorial(n)==0
    return total//factorial(n)

def matrices(n,code):
    pairs=list(combinations(range(n),2))
    A=[[0]*n for _ in range(n)]
    E=[[None]*n for _ in range(n)]
    assert 0<=code<1<<len(pairs)
    for i,(a,b) in enumerate(pairs):
        A[a][b]=(code>>i)&1
        A[b][a]=1-A[a][b]
        E[a][b]=E[b][a]=i
    TT=[]; C=[]
    for a,b,c in combinations(range(n),3):
        # Induced subtournament is transitive iff its sorted outdegrees are 0,1,2.
        if A[a][b]+A[a][c]==A[b][a]+A[b][c]==A[c][a]+A[c][b]==1:
            C.append((a,b,c))
        else:TT.append((E[a][b],E[a][c],E[b][c]))
    return A,TT,C,len(pairs)

def balanced(A,cycles):
    n=len(A)
    for a,b,c in cycles:
        # Compute three attachment classes directly. Do not use the proposal module.
        u,v,w=(a,b,c) if A[a][b] else (a,c,b)
        anchor=(u,v,w)
        classes=[{u},{v},{w}]
        good=True
        for j in range(n):
            if j in anchor:continue
            options=[i for i in range(3) if A[j][anchor[(i+1)%3]] and A[anchor[(i+2)%3]][j]]
            if len(options)!=1:
                good=False;break
            classes[options[0]].add(j)
        if good and max(map(len,classes))-min(map(len,classes))<=1 and all(
                A[x][y] for i in range(3) for x in classes[i] for y in classes[(i+1)%3]):
            return True
    return False

def main():
    src,cert=map(Path,sys.argv[1:])
    data=decompress(decodebytes(cert.read_bytes()))
    assert data.startswith(b"N87FRAC1")
    pos=8; proven={}; census={}
    for line in src.read_text().splitlines():
        n,codes=json.loads(line)
        census[n]=burnside(n)
        assert len(codes)==len(set(codes))==census[n]
        if n not in (6,7,8):continue
        a=b=0
        for code in codes:
            A,TT,C,m=matrices(n,code)
            d=data[pos];pos+=1
            if d==0:
                assert balanced(A,C)
                a+=1
                continue
            L=len(TT)
            y=data[pos:pos+L];pos+=L
            z=data[pos:pos+m];pos+=m
            assert len(y)==L and len(z)==m
            sums=list(z)
            for yy,tt in zip(y,TT):
                for j in tt:sums[j]+=yy
            assert all(s>=d for s in sums)
            assert 2*sum(y)+sum(z)<=d*(n*n//3-1)
            b+=1
        proven[n]={"balanced":a,"upper_bound_certificates":b}
    assert pos==len(data) and set(proven)=={6,7,8}
    print(json.dumps({"independent_odd_cycle_burnside":census,"results":proven,
          "certificate_sha256":hashlib.sha256(cert.read_bytes()).hexdigest(),
          "input_sha256":hashlib.sha256(src.read_bytes()).hexdigest()},sort_keys=True))
if __name__=="__main__":main()
