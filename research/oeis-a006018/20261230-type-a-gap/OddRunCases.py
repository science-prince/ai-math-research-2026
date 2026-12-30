#!/usr/bin/env python3
"""Exact origin parity balance for actual pure-odd third-row tails."""
import json,sys,math
from hashlib import sha256
ANCHORS=json.loads('{"1":[127,["1","e","8"]],"2":[243,["45","ba","ea"]],"3":[6297,["203","dfc","46"]],"4":[9655,["bed6","4129","f7"]],"5":[9655,["1d75","fe28a","1ff0a6"]],"6":[8691,["9ffffd","600002","3fff19"]],"7":[34888,["9393fff","6dfe000","1f84cc10"]],"8":[580200,["affff29b","50000d64","101127cef"]],"9":[580200,["ffaa38004","55c7ffb","53267ffff"]],"10":[76363,["39000096d6","c6ffff6929","ab216ffff"]],"11":[196728,["435b0040002","fca4ffbfffc","bfffdec9453"]],"12":[196728,["b8d64f","ffffef4529b0","15e1c5c02104f"]],"13":[385201,["ba5f0fff4209","f45a1f584bff6","b337efa7bfdef"]],"14":[868704,["12010000835a4e","edfeffff7ca5b1","158000017dd965"]],"15":[868704,["882000010378505","77dffffefc87afa","1ffffa9841da9427"]],"16":[3988138,["c883000000040b27","377cfffffffbf4d8","7d0004bfffff"]],"17":[3988339,["100008032e25b3b","ffeffff7fcd1da4c4","680000000001ff400"]],"18":[353912,["ec89b00017ab868aaf","137647ffa854797550","13a100800404000011d"]],"19":[5926235,["30043b4ca8b1a767f7","fcffbc4b3574e589808","19347fffdfffff627239"]],"20":[464861,["1dcb80cae9bef","ffffffec2347f3516410","7c000012000810c4aac1"]],"21":[2276015,["ffedb59fa888410000004","124a605777beffffffb","4f66d6d883dbf"]],"22":[4097683,["865106a2c57b9b7","fffffff79aef95d3a84648","1fffff2e9c39ff150910820"]],"23":[892502,["df4909bc490004000000046","20b6f643b6bedbeffffffb9","ac00000000412090affe34b"]],"24":[5605184,["ffffffe17d934b7ea2244914","1e826cb4815ddbb6eb","1fffffecd4c36342288000008"]],"25":[5605481,["f258a0000000000000302fc7e","da75fffffffffffffcfd0381","42576fffffffffffdd5044e2"]]}')

def step(a,m):
    b=(1<<m)-1
    out=[]
    births=[]
    for w in a:
        d=0
        if not w&1:
            c=((w|b)+1)&~(w|b)
            d=c.bit_length()-1
            w|=c;b|=c
        out.append(w>>1);births.append(d)
    return tuple(out),births

def least(word):
    p=len(word)
    return next(j for j in range(1,p+1) if p%j==0 and all(word[i]==word[i%j] for i in range(p)))


def classify(k):
    J,h=ANCHORS[str(k)]
    m=4*k;d=m+1
    q=tuple(int(w,16) for w in h)
    seen={}
    word=[]
    while q not in seen:
        seen[q]=len(word)
        q,b=step(q,m);word.append(b)
    B0=seen[q];P=len(word)-B0
    arr=word[B0:]
    if any(b[1]>m for b in arr):return None
    assert all(b[2] in (0,d) for b in arr)
    f=[bool(b[2]==0) for b in arr] # residual short opens, complementary to true third row
    P=least(f);f=f[:P]

    assert d*2%P==0 and all(f[(i+d)%P] != f[i] for i in range(P))
    runs=[]
    for a in range(P):
        if not f[a] or f[(a-1)%P]:continue
        n=1
        while f[(a+n)%P]:n+=1
        runs.append((J+B0+a,n))
    even=[(x,n) for x,n in runs if n%2==0]
    rep=even[0] if even else None
    return dict(k=k,d=d,leastSignPeriod=P,residualPositiveRuns=len(runs),evenRunCount=len(even),firstEvenRun=rep)

out=[z for k in ([int(a) for a in sys.argv[1:]] or list(range(1,26))) if (z:=classify(k)) is not None]
for row in out: print(json.dumps(row,separators=(',',':')))
print("record SHA256",sha256(json.dumps(out,separators=(',',':')).encode()).hexdigest())
