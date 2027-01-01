"""One bounded literal recurrence elimination to find d=42 mod 64 certificates."""
import json
from hashlib import sha256
Q,W=8192,2729
N=Q-1+W
A=[0,0,1,2]
basis={}
results={}
for n in range(N+1):
    i=n+2
    if i==len(A):
        A.append((A[i-4]<<4)^(A[i-3]<<2)^(A[i-2]<<1))
    v,w=A[i],1<<n
    assert v.bit_length()<=n+1
    while v:
        d=v.bit_length()-1
        if d in basis:
            a,b=basis[d];v^=a;w^=b
            continue
        basis[d]=v,w
        if d<Q and d%64==42 and n-d<=W:
            s=[k-d for k in range(d,n+1) if (w>>k)&1]
            assert s and s[-1]==n-d
            c=0
            for j in s:c^=A[d+j+2]>>d
            assert c==1
            results[d]=s
        break
p={"period":Q,"maximum_row_offset":W,"residues":{d:results[d] for d in sorted(results)}}
canon=json.dumps(p,separators=(",",":"))+"\n"
print(canon,end="")
