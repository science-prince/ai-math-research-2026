from math import factorial
from time import perf_counter
import json,sys,hashlib

def weights(n):
    f=[factorial(i) for i in range(n+1)]
    return [[f[n]//(f[i]*f[j-i]*f[n-j]) if i<=j else 0
             for j in range(n+1)] for i in range(n+1)]

def grid_direct(r,s,cols):
    wr,ws=weights(r),weights(s)
    total=0
    m=len(cols)
    # Maximal interval of common 1s horizontally; check neighbors vertically.
    for a in range(r+1):
        for b in range(a,r+1):
            mask=(1<<(b+1))-(1<<a)
            start=None
            shared=0
            for k in range(m+1):
                curr=cols[k] if k<m else 0
                if curr&mask==mask:
                    if start is None: start,shared=k,curr
                    else: shared&=curr
                elif start is not None:
                    if (a==0 or not shared&(1<<(a-1))) and (b==r or not shared&(1<<(b+1))):
                        total+=wr[a][b]*ws[start][k-1]
                    start=None
    return total

def dp(r,s):
    wr,ws=weights(r),weights(s)
    rows=r+1
    masks=range(1<<rows)
    bands=[(a,b,(1<<(b+1))-(1<<a),wr[a][b])
           for a in range(rows) for b in range(a,rows)]
    dp={(-1,)*rows:(0,1,0)}
    peak=0
    for i in range(s+2):
        nxt={}
        allowed=[0] if i==s+1 else masks
        lut=ws[i-1] if i else None
        for st,(past,num,enc) in dp.items():
            endings=[]
            if i:
                for a,b,mask,cw in bands:
                    p=-1
                    for j in range(a,b+1):
                        if st[j]<0:
                            p=-1;break
                        p=max(p,st[j])
                    if p<0 or (a and 0<=st[a-1]<=p) or (b<r and 0<=st[b+1]<=p):
                        continue
                    endings.append((mask,cw*ws[p][i-1]))
            for mask in allowed:
                bonus=sum(w for band,w in endings if mask&band!=band)
                dest=tuple((v if v>=0 else i) if (mask>>j)&1 else -1 for j,v in enumerate(st))
                p=past+bonus
                e=(enc<<rows)|mask
                old=nxt.get(dest)
                if old is None or p>old[0]:
                    nxt[dest]=(p,num,e)
                elif p==old[0]:
                    nxt[dest]=(p,num+old[1],min(e,old[2]))
        dp=nxt
        peak=max(peak,len(dp))
    val,num,enc=dp[(-1,)*rows]
    enc>>=rows
    seq=[(enc>>(rows*(s-k)))&((1<<rows)-1) for k in range(s+1)]
    assert grid_direct(r,s,seq)==val
    return val,num,peak,seq

def sym(n):
    return dp(0,n)[0]

def brute(r,s):
    from itertools import product
    best=-1; count=0
    for cols in product(range(1<<(r+1)),repeat=s+1):
        x=grid_direct(r,s,cols)
        if x>best:best,count=x,1
        elif x==best:count+=1
    return best,count

for r,s in ((0,6),(1,2),(1,3),(2,2),(2,3),(3,2)):
    assert dp(r,s)[:2]==brute(r,s),(r,s,dp(r,s),brute(r,s))

pairs=[(1,n-1) for n in range(3,51)]+[(2,n-2) for n in range(4,23)]+[(3,n-3) for n in range(6,14)]+[(4,n-4) for n in range(8,11)]
out=[]
for r,s in pairs:
    v,num,peak,seq=dp(r,s)
    unbroken=sym(r+s)
    assert v==unbroken, (r,s,v,unbroken)
    out.append([r,s,v,num,peak,seq,unbroken])
raw="".join(json.dumps(x,separators=(',',':'))+"\n" for x in out).encode()
print("ROWS",len(out),"SHA256",hashlib.sha256(raw).hexdigest())
print("LAST",out[-1])
for r in range(1,5):
    rr=[x for x in out if x[0]==r]
    print("GRID",r,"N_RANGE",rr[0][0]+rr[0][1],rr[-1][0]+rr[-1][1],"LAST_EXACT",rr[-1][2],"LAST_PROFILES",rr[-1][3],"LAST_PEAK",rr[-1][4])
