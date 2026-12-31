from collections import Counter
import hashlib, json, sys
# Literal, labelled reflect -> add stem -> binary mirror -> decode; no pointer updater.
N=int(sys.argv[1]) if len(sys.argv)>1 else 1024
sys.setrecursionlimit(10000)
def reflect(f):
    return tuple((v,reflect(ch)) for v,ch in reversed(f))
def encode(f):
    if not f:return None
    (v,c),*s=f
    return v,encode(c),encode(s)
def mirror(t):
    if t is None:return None
    v,a,b=t
    return v,mirror(b),mirror(a)
def decode(t):
    if t is None:return ()
    v,a,b=t
    return ((v,decode(a)),)+decode(b)
def step(f,n):
    return decode(mirror((n,encode(reflect(f)),None)))
def shape(f):
    return tuple(shape(c) for _,c in f)
def word(z):
    return ''.join('('+word(c)+')' for c in z)
def mismatch(x,y,path=()):
    if len(x)!=len(y):return path,len(x),len(y)
    for j,(a,b) in enumerate(zip(x,y),1):
        m=mismatch(a,b,path+(j,))
        if m is not None:return m
    return None
def childmap(f):
    out={0:tuple(v for v,_ in f)}
    def rec(v,c):
        out[v]=tuple(w for w,_ in c)
        for w,k in c:rec(w,k)
    for v,c in f:rec(v,c)
    return out
def audit(c):
    d={v:li[-1] if li else 0 for v,li in c.items()}
    l={v:li[0] if li else 0 for v,li in c.items()}
    p={v:pre for li in c.values() for pre,v in zip((0,)+li,li)}
    q={v:nex for li in c.values() for v,nex in zip(li,li[1:]+(0,))}
    return d,l,p,q
def partition(edges,arities):
    adj={v:w for v,w in edges.items() if v}
    prev=set(adj.values())-{0}
    ret=Counter(); colors=Counter()
    for v in adj.keys()-prev:
        word=[]
        while v:
            word.append(arities[v]);v=adj[v]
        ret[len(word)]+=1
        colors[tuple(word)]+=1
    return ret,colors
def local(c):
    l=set();r=set();ch=set();s3=set();s5=set()
    d,f,p,q=audit(c)
    for v,a in c.items():
        if len(a)==2 and not d[a[0]] and not d[a[1]]:ch.add(a)
        if len(a)>=3 and not d[a[0]]:l.add(a[:2])
        if len(a)>=3 and not d[a[-1]]:r.add(a[-2:])
        if v and len(a)==1 and not d[a[0]]:
            if p[v] and not q[v]:s3.add((v,a[0]))
            if q[v] and not p[v]:s5.add((v,a[0]))
    return l,r,ch,s3,s5
def end(d,v):
    while d[v]:v=d[v]
    return v
f=();old={0:()};oldloc=local(old)
hc=[Counter()];loc=[oldloc];variants={}
marks=[];hist_pass=[];path_pass=[];rich_pass=[];known=[]
phase=((0,1,0),(0,0,0),(0,0,1),(1,0,1),(1,1,1),(1,1,0))
for n in range(1,N+1):
    f=step(f,n);c=childmap(f)
    d,l,p,q=audit(c)
    od,ol,op,oq=audit(old)
    assert l[0]==n and not d[n] and not p[n] and q[n]==od[0]
    if n>=2:assert d[0]==end(od,od[0])
    inv={y:(x or n) for x,y in od.items() if y}
    for v in range(1,n):
        assert l[v]==op[v] and q[v]==od[v]
        assert d[v]==(end(od,op[v]) if op[v] else 0)
        assert p[v]==inv.get(v,0)
    for v in range(1,n+1):
        assert (bool(d[v]),bool(q[v]),bool(p[v]))==phase[(n-(0 if v==1 else v))%6]
    h=Counter(map(len,filter(None,c.values()))); hc.append(h)
    a={v:len(li) for v,li in c.items()}
    H_L,W_L=partition(l,a); H_R,W_R=partition(d,a)
    assert H_L==hc[n-1]+Counter({1:1})
    if n>=2:
        h_right,_=partition(od,{v:len(li) for v,li in old.items()})
        g=1;v=od[0]
        while od[v]:g+=1;v=od[v]
        h_right[g]-=1;h_right[g+1]+=1
        assert h==h_right
    now=local(c);loc.append(now)
    L,R,C,S3,S5=now; oL,oR,oC,oS3,oS5=oldloc
    assert S3=={(y,x) for x,y in oC}
    assert S5=={(y,x) for x,y in oL}
    assert C==oS5|({(2,1)} if n==2 else set())
    assert R==oS3
    if n>=5:assert R==loc[n-4][0]
    if not d[d[0]]:
        marks.append(n)
        if n>=2:
            assert W_L[(1,0)]-W_R[(1,0)]==len(S3)-len(S5)
        if H_L==H_R:
            path_pass.append(n)
            x,y=shape(f),shape(reflect(f))
            variants[n]=dict(mirror=x==y,first10=W_L[(1,0)],last10=W_R[(1,0)],
                             mismatch=mismatch(x,y),
                             wordsha=hashlib.sha256(word(x).encode()).hexdigest())
        if W_L==W_R:rich_pass.append(n)
        if shape(f)==shape(reflect(f)):known.append(n)
    if n>=2 and n-1 in marks and h==hc[n-2]+Counter({2:1}):
        hist_pass.append(n-1)
    old=c;oldloc=now
assert hist_pass==[i for i in path_pass if i<N]
for i in hist_pass:
    v=variants[i];v['cMinus']=len(loc[i-1][2]);v['cPlus']=len(loc[i+1][2])
    if i>=2:assert v['first10']-v['last10']==v['cMinus']-v['cPlus']

def parse(s):
    it=iter(range(1,len(s)//2+1))
    stack=[(0,[])]
    for ch in s:
        if ch=='(':stack.append((next(it),[]))
        else:
            v,a=stack.pop();stack[-1][1].append((v,tuple(a)))
    assert len(stack)==1
    return tuple(stack[0][1])

# Synthetic limitation: signatures can match without true mirror symmetry.
syn=parse('()(()())((())(()))()')
z=childmap(syn);d,l,p,q=audit(z);arity={v:len(li) for v,li in z.items()}
rawL,deckL=partition(l,arity);rawR,deckR=partition(d,arity)
assert shape(syn)!=shape(reflect(syn)) and rawL==rawR and deckL==deckR
assert len(local(z)[0])==len(local(z)[1])
assert len(local(z)[3])==len(local(z)[4])
assert all(len(li)!=1 or not d[li[0]] for li in z.values())
assert all(d[c] for li in z.values() for c in li[1:-1])
L0=(); S=(L0,); C0=(L0,L0); V=(S,S); U=(S,(C0,C0),S)
def W(x):return (C0,(S,x,S),C0)
x,y=C0,V
for h in range(3):
    for k in range(4):
        F=(L0,x)+(U,)*k+(y,L0)
        g=parse(word(F)); z=childmap(g)
        d,l,p,q=audit(z); a={v:len(li) for v,li in z.items()}
        m=len(z)-1
        assert m==10+24*h+12*k and F!=shape(reflect(g))
        assert partition(l,a)==partition(d,a)
        assert Counter((bool(d[v]),bool(q[v]),bool(p[v])) for v in range(1,m+1))==Counter(phase[(m-(0 if v==1 else v))%6] for v in range(1,m+1))
        assert len(local(z)[0])==len(local(z)[1])
        assert len(mismatch(F,shape(reflect(g)))[0])==2+2*h
    x,y=W(x),W(y)
print(json.dumps(dict(N=N,marks=len(marks),hist_over_4=[i for i in hist_pass if i>4],rich_over_4=[i for i in rich_pass if i>4],known=known,synthetic=dict(base_n=10,signature_equal=True,L_equals_R=True,padding_instances=12),witness={n:v for n,v in variants.items() if n>4}),separators=(',',':')))
