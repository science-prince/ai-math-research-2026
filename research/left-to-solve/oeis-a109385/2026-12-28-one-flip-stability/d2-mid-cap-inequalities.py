from math import comb
from collections import Counter

fail=[]
stat=Counter()
for m in range(29,120):
    Bmax=(m+4)//3-2
    W=[[comb(m,b)*comb(b,a) if a<=b else 0 for b in range(Bmax+1)] for a in range(Bmax+1)]
    K=[max(row[b] for row in W) for b in range(Bmax+1)]
    Ts=[5*sum(K[:j+1]) for j in range(Bmax+1)]
    T=lambda j:Ts[j] if j>=0 else 0
    for B in range(6,Bmax+1):
        peak=comb(m+2,B)*comb(B,B//2)
        U1=K[B]+(W[B//2][B-1]+W[B//2-1][B-1])*2
        last=peak-U1
        checks={
            'miss_top':4*K[B-1]+T(B-2)<peak,
            'omit_4':K[B]+3*K[B-1]+T(B-2)<peak,
            'late_start':max(W[c][B] for c in range(B-2,B+1))+4*K[B-1]+T(B-2)<peak,
            'miss_ninth_no11':T(B-3)<last,
            'miss_ninth_with11':3*K[B-2]+T(B-4)<last,
        }
        peakWrong=-1; arg=None
        for c in range(2,B-2):
            for w in range(c-1):
                if c in (B//2,(B+1)//2) and w==c-2:continue
                mid=max(W[u][B-1]+W[u][B-2] for u in range(w+1,c))
                v=W[c][B]+2*W[c][B-1]+W[c][B-2]+W[w][B-2]+2*mid+T(c-2)
                if v>peakWrong:peakWrong=v;arg=(c,w,mid)
        checks['wrong_balanced']=peakWrong<peak
        for k,v in checks.items():
            if not v:
                fail.append((m,B,k,arg))
            else:stat[k]+=1
print(stat)
print('failure_count',len(fail))
print('failure_by_reason', sorted(Counter(k for m,B,k,p in fail).items()))
assert not fail, fail[:100]
