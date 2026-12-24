from collections import Counter,defaultdict
def mid(a,b):return a[0]+b[0],a[1]+b[1]
def canon(a,b):return (a,b) if a<b else (b,a)
def grow(t,corner=False):
    if corner:
        front={((0,0),(-1,0)),((0,0),(0,1))}
        base={((i,-(i%2)),(i+1,-(1-i%2))) for i in range(t+5)}
    else:
        front={((0,0),(0,1)),((0,1),(0,0))}
        base=set()
    edges={canon(*e) for e in front}|base
    mids={mid(*e) for e in edges}
    deg=Counter(a for e in edges for a in e)
    for n in range(1,t+1):
        yield n,front,deg,edges
        todo=defaultdict(set)
        for a,b in front:
            if deg[b]!=1: continue
            x,y=b;u=x-a[0];v=y-a[1]
            for h in [-1,1]:
                d=max(abs(u)+abs(v),1)
                c=(x+(u-h*v)//d,y+(v+h*u)//d)
                if (c[1]+2<(-2*c[0] if corner else 2*abs(c[0]))) or mid(b,c) in mids:continue
                todo[mid(b,c)].add((b,c))
        front=set()
        for q,L in todo.items():
            if len({canon(*e) for e in L})!=1:continue
            front.update(L)
            a,b=next(iter(L))
            deg[a]+=1;deg[b]+=1
            mids.add(q);edges.add(canon(a,b))
def count(f):return len({canon(*e) for e in f})
if __name__=='__main__':
    C=[0]+[count(f) for n,f,*_ in grow(513,True)]
    W=[0]
    for n,f,d,e in grow(1025):
        W.append(count(f))
        if n&(n-1)==0:
            act=[(a,b) for a,b in f if d[b]==1]
            print(n,count(f),len(act),act[:4],len(e))
    for k in range(1,10):
        m=2**k
        print('first mismatch',m,next(((i,W[m+i],2*C[i]) for i in range(1,m+1) if W[m+i]!=2*C[i]),None))
    print('corner',C[:53])
