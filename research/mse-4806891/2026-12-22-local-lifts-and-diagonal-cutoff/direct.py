from math import isqrt
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1500
MOD=64*63*65
sq=bytearray(MOD)
for x in range(MOD): sq[x*x%MOD]=1
aa=[n*n for n in range(isqrt(2*N*N)+1)]
hits=[]
nAB=0
nPi=0
# Divide divisibility into an explicit optional search gate. The proof supplies this gate.
step = 12 if (len(sys.argv)<3 or sys.argv[2]=='12') else 1
for e in range(step,N+1,step):
    E=e*e
    for b in range(1,isqrt(E//2)+1):
        B=aa[b]
        R2=4*E*B
        # With b nearest, a>=b; the disc constraint and V<=E imply A<=2E-B.
        for a in range(b,isqrt(2*E-B)+1):
            nAB+=1
            A=aa[a]
            U=E+B-A
            V2=R2-U*U
            if V2<0 or not sq[V2%MOD]:continue
            v=isqrt(V2)
            if v*v!=V2:continue
            for V in (v,-v) if v else (0,):
                if V>E or U+V<2*B:continue
                nPi+=1
                C=B+E-V
                D=B+2*E-U-V
                if not (sq[C%MOD] and sq[D%MOD]):continue
                c,d=isqrt(C),isqrt(D)
                if c*c==C and d*d==D and min(a,b,c,d)>0 and abs(a-b)<e<a+b and abs(c-d)<e<c+d:
                    hits.append((a,b,c,d,e))
print(f"Independent direct-square replay step {step}, e<={N}: {nAB} triples (e,b,a); {nPi} geometric survivors; hits {len(hits)}.")
assert not hits,hits
