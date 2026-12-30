import hashlib,json,sys
lines=[json.loads(x) for x in sys.stdin if x.strip()]
start,a,b,stop=lines
lo,hi=start["begin"],start["end"]
assert (lo,hi)==(1377935720698,1378935720698)
assert hi-lo==10**9 and start["workers"]==2
assert a["exit"]==b["exit"]==0 and stop["pair_match"]
x,y=(json.loads(r["stdout"]) for r in (a,b))
assert (x["lo"],x["hi"])==(y["lo"],y["hi"])==(lo,hi)
assert x["digest"]==y["digest"]=="4d8f91feab16e7e781434ba6951f6483635239ecaa5a1965d188f27529404fc0"
grid=lo+(1-lo)%24
first=grid
totals=[0,0,0,0]
for k,row in enumerate(x["blocks"]):
    b,n,pr,pre,op=row
    assert b==grid and 0<n<=10**6 and 0<=op<=pre<=pr<=n
    assert n==10**6 or k==len(x["blocks"])-1
    assert b+24*(n-1)<hi
    grid+=24*n
    for h,v in enumerate(row[1:]):totals[h]+=v
assert 0<=grid-hi<24
assert x["nBlocks"]==y["nBlocks"]==len(x["blocks"])==42
assert x["totals"]==y["total"]==totals==[41666667,4474193,2394864,0]
assert x["digest"]==hashlib.sha256(json.dumps(x["blocks"],separators=(",",":")).encode()).hexdigest()
qmax=1378935720698
assert 8*(qmax-1)<11031485765581<8*qmax
assert qmax+24*1175000 < 1381000000000 < 2**52
assert 1175000**2 < 1381000000000 and qmax < 1175000**2
print("pilot endpoints, block coverage, primality data totals, paired hash and integer arithmetic margins verified")
print(first,grid,totals)
