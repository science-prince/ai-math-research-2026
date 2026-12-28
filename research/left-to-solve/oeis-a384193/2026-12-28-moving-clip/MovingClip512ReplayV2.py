import time, hashlib
ref=[1,3,5,13,17,59,81,219,257,899,1301,3381,4357,15245,20753,56123,65809,230331,332049,867227,1118465,3914627,5312837,14400365,16847169,58964835,85266693,221592365,285561153,999119715,1358954837,3674219349,4312076629,15094059861]
E=lambda x,y,z:(x+y+z)==1
def direct(T):
    U={(0,0)};D=set(); ans=[]; frames=[]
    for t in range(T+1):
        ans.append(sum((1<<i) for i in range(t+1) if (i//2,0) in (D if i&1 else U)))
        if t%2==0: frames.append(U)
        Ud=set(U)
        Ds={(x,y) for x,y in D}|{(x,y) for x,y in U}|{(x-1,y) for x,y in U}|{(x,y-1) for x,y in U}
        Uc=U|D|{(x+1,y) for x,y in D}|{(x,y+1) for x,y in D}
        U={(x,y) for x,y in Uc if ((x,y) in U)^E((x,y) in D,(x-1,y) in D,(x,y-1) in D)}
        D={(x,y) for x,y in Ds if ((x,y) in D)^E((x,y) in Ud,(x+1,y) in Ud,(x,y+1) in Ud)}
    return ans,frames
def prefix(a,b,T,mask):
    d=1
    while d<T:
        b ^= a & (b<<d)
        a &= (a<<d) | ((1<<d)-1)
        a &= mask
        b &= mask
        d *= 2
    return a,b
def maskgate(a,b,c):
    return a^b^c^(a&b&c)
def temporal(P,Q,T,periods,returnall=False,stamp=()):
    mask=(1<<T)-1
    ave=[0]*(Q+1);bve=[0]*(Q+1)
    diffs={k:0 for k in periods};diag_diffs={k:0 for k in periods};result=[];cells=0
    captured={n:[] for n in stamp}
    for p in range(P+1):
        av=[0]*(Q+1);bv=[0]*(Q+1)
        for q in range(Q+1):
            lower=ave[q-1] if q else 0
            west=av[q-1] if q else 0
            h=bve[q-1] if q else 0
            g=bve[q]
            bz0=maskgate(0,lower,west); bz1=maskgate(mask,lower,west)
            f0=lower^maskgate(h,bz0,g); f1=lower^maskgate(h,bz1,g)
            s,t=prefix(f0^f1,f0,T,mask)
            v=(((s if p==q==0 else 0)^t)<<1)|int(p==q==0)
            av[q]=v
            bv[q]=maskgate(v,lower,west)
            cells+=1
            for k in periods:
                d=v^(v>>k)
                diffs[k]|=d
                if p==q:diag_diffs[k]|=d
        ave,bve=av,bv
        if returnall:result.append(av)
        for n in stamp:
            captured[n].append(sum(((v>>n)&1)<<q for q,v in enumerate(av)))
    at={k:(diffs[k]&((1<<(T+1-k))-1)).bit_length() for k in periods}
    dia={k:(diag_diffs[k]&((1<<(T+1-k))-1)).bit_length() for k in periods}
    return at,dia,result,cells,{n:tuple(rows) for n,rows in captured.items()}


def spatial(P,Q,T,stamp,ref_frames=None):
    mask=(1<<(Q+1))-1
    A=[0]*(P+1); A[0]=1
    captured={}
    for n in range(T+1):
        if n in stamp: captured[n]=tuple(A)
        if n==T: break
        B=[0]*(P+1); prev=0
        for p,v in enumerate(A):
            B[p]=maskgate(v,(prev<<1)&mask,(v<<1)&mask)
            prev=v
        nxt=[0]*(P+1); prev=bd=0
        for p, (v,b) in enumerate(zip(A,B)):
            nxt[p]=((prev<<1)^maskgate(bd<<1,b,bd))&mask
            prev=v;bd=b
        A=nxt
    return captured
seq,frames=direct(33)
assert seq==ref
_,_,clip,_,_=temporal(33,33,len(frames)-1,[],True)
cnt=0
for n,U in enumerate(frames):
    assert all(0<=n-x<=33 and 0<=n-x-y<=33 for x,y in U)
    for p in range(34):
        for q in range(34):
            assert (clip[p][q]>>n)&1==((n-p,p-q) in U),(n,p,q)
            cnt+=1
print("source_ref_terms",len(ref),"literal_clip_bits",cnt,flush=True)
P=512;T=8192
t0=time.monotonic()
stamps=[5217,5218,6242,7265,7266]
at,dia,_,cells,Tstate=temporal(P,P,T,[256,512,1024,2048,4096],stamp=stamps)
print("temporal pass",at, "diagonal",dia,"cells",cells,"elapsed",time.monotonic()-t0,flush=True)
ps=[(k,v) for k,v in at.items() if v<T+1-k]
assert ps
period,onset=ps[0]
assert stamps==sorted({onset-1,onset,onset+period//2,onset-1+period,onset+period})
t0=time.monotonic()
S=spatial(P,P,stamps[-1],stamps)
assert S==Tstate
print('independent_full_state_matches',len(stamps),'exact_vertex_bits_compared',(P+1)**2*len(stamps))
assert S[onset]==S[onset+period]
def first(a,b):
    for p,(x,y) in enumerate(zip(S[a],S[b])):
        d=x^y
        if d:
            q=(d&-d).bit_length()-1
            return p,q,(x>>q)&1,(y>>q)&1
    return None
assert first(onset,onset+period//2) is not None
assert first(onset-1,onset-1+period) is not None
print("spatial pass","onset",onset,"leastP",period,"mismatch at half",first(onset,onset+period//2),"previous state diff",first(onset-1,onset-1+period),"elapsed",time.monotonic()-t0,flush=True)

width_bytes=(P+8)//8
for n in stamps:
    digest=hashlib.sha256(b"".join(word.to_bytes(width_bytes,"little") for word in S[n])).hexdigest()
    print("state",n,"513 little-endian rows x 65 bytes","SHA256",digest)
assert (onset,period)==(5218,2048)
assert first(onset,onset+period//2)==(2,464,1,0)
assert first(onset-1,onset-1+period)==(52,512,1,0)

# Independently generate Pascal rows using XOR shifts, not the submask formula.
# Extend rows by zeros on the right and include all possible nonzero doubles.
w=1; pairs=0; nonzero=0; nonpure=0; primitive=0; maxroot=0
N=512
for n in range(N+1):
    for j in range(n+1):
        assert (w>>j)&1 == int((j&n)==j)
    for p in range(1,n+1):
        mask=(1<<p)-1; v=p&-p
        for j in range(n+1-p):
            s=(w>>j)&mask; r=(w>>(j+p))&mask
            pairs+=1
            if s==0 or s!=r: continue
            nonzero+=1
            if p!=v:
                nonpure+=1
                assert (((s>>v)|(s<<(p-v)))&mask)==s,(n,j,p,v)
            least=next(d for d in range(1,p+1) if p%d==0 and (((s>>d)|(s<<(p-d)))&mask)==s)
            assert least & (least-1)==0,(n,j,p,least)
            if least==p:
                primitive+=1; maxroot=max(maxroot,p)
    w ^= w<<1
print("literal_pascal_rows",N+1,"candidate_pairs",pairs,"nonzero_squares",nonzero,"nonpow2_candidate_lengths",nonpure,"primitive",primitive,"largest_primitive_length",maxroot)
