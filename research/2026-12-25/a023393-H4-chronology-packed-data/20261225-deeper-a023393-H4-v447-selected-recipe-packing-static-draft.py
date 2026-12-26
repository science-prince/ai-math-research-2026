import base64, gzip, hashlib, itertools, json, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (100*1024**2,100*1024**2))
Y=json.load(sys.stdin)
raw=gzip.decompress(base64.b64decode(Y['raw']))
assert hashlib.sha256(raw).hexdigest()=="6a0dabe11b52301fabbc6403c7bb421c4e612c2f47efe414fb664f2e6f0b4ed9"
boxes=Y['boxes']
assert hashlib.sha256(boxes.encode()).hexdigest()=="b035d9324c5858b5c35e32a33b9d86332a40807a3829d03439eb48fd0061c65f"
B=json.loads(boxes)['boxes']
X=json.loads(raw)
shape=[]
for p in itertools.permutations(range(2,6)):
    h=p.index(5)
    if p.index(2)>h:continue
    for s in itertools.combinations(range(6),4):
        if any(s[j+2]-s[j]==2 for j in range(2)):continue
        if any(abs(s[j]-s[h])==1 for j in range(4) if j!=h):continue
        shape.append(((6,)+p,(0,)+s))
gaps=[(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2)]
assert len(shape)==18 and len(gaps)==12
def pkey(a,b):return 8*min(a,b)+max(a,b)
def recipe(c,*pr):return (c,tuple(sorted(pkey(a,b) for a,b in pr)))
def recipes(b,s,g,i,j):
    w=[recipe(-1000000*(j<i),(b[i],b[j])) if i!=j else recipe(0)]
    if i==0 and j>0:w.append(recipe(127850*s[j],(6,7),(b[j],7)))
    if j==0 and i>0:w.append(recipe(127850*(5-s[i])-1000000,(6,7),(b[i],7)))
    if i>0 and j>0 and s[i]<s[j]:w.append(recipe(127850*(s[j]-s[i]-1),(b[i],7),(b[j],7)))
    if g is not None:
        for a,c in itertools.product(range(2),repeat=2):
            k=-1000000*((g[a]<i)+(j<=g[c])+(g[c]<g[a]))
            pairs=[(b[i],a),(c,b[j])]
            if a!=c:pairs.append((a,c))
            w.append(recipe(k,*pairs))
    assert len(w)<=6
    return w
metric=dict(flat=0,corner=0,adj=0,token_lengths={},memberships=0,split=0,leaves=0)
unique=set()
def encode(s,g,kind,z):
    _,vv,recs=z[:3]
    assert len(vv)==len(recs) and 1<=len(vv)<=8
    digs=[]
    b,k=shape[s]
    for i,j,rr in zip(vv,vv[1:]+vv[:1],recs):
        assert 0<=i<5 and 0<=j<5
        r=recipe(rr[0],*rr[1])
        w=recipes(b,k,g,i,j)
        ds=w.index(r)
        digs.append(8*i+ds)
        metric['memberships']+=1
    p=1
    for d in reversed(digs):p=64*p+d
    # Independent decoder witness: recover all ordered vertices/recipes,
    # not just the total weight (two different cycles can have same sum).
    out=[]
    q=p
    while q!=1:
        q,i=divmod(q,64)
        out.append(divmod(i,8))
    assert [v for v,d in out]==vv
    assert [recipes(b,k,g,i,j)[d] for (i,d),(j,_) in zip(out,out[1:]+out[:1])]==[recipe(c,*rs) for c,rs in recs]
    unique.add(p)
    metric[kind]+=1
    lengths=metric['token_lengths']
    lengths[str(len(digs))]=lengths.get(str(len(digs)),0)+1
    return p if kind=='flat' else -p
L=[];G=[];group_index={};tree=[]
def visit(node):
    idx=len(tree)
    tree.append(None)
    tag=node[0]
    if tag=='split':
        metric['split']+=1
        _,d,p,l,r=node
        left=visit(l);right=visit(r)
        tree[idx]=[1,d,p,left,right]
        return idx
    assert tag=='all' and len(node[1])==18
    assert len(L)==metric['leaves']
    tree[idx]=[0,len(L)]
    metric['leaves']+=1
    leaf=[]
    for i,case in enumerate(node[1]):
        tag=case[0]
        if tag=='adj':
            metric['adj']+=1
            leaf.append(0)
        elif tag=='big':
            leaf.append(encode(i,None,'flat',case[1]))
        else:
            assert tag=='lowcases' and len(case[1])==12
            group=tuple(encode(i,gaps[j],k,z) for j,(k,z) in enumerate(case[1]))
            if group not in group_index:
                group_index[group]=len(G)
                G.append(group)
            leaf.append(-group_index[group]-1)
    L.append(leaf)
    return idx
assert visit(X['tree'])==0
assert metric['split']==167 and metric['leaves']==len(B)==168
assert (metric['flat'],metric['corner'],metric['adj'])==(6076,199,1644)
metric['unique_cycles']=len(unique)
metric['unique_groups']=len(G)
metric['recorded_nodes']=len(tree)
def arr(xs):return "#["+",".join(map(str,xs))+"]"
lean=["namespace A023393HighestPackedAtlas", "def boxBook : Array (Array Nat × Array Nat) := #[",
      ",\n".join("("+arr(l)+","+arr(h)+")" for l,h in B), "]",
      "def splitBook : Array (Array Nat) := #[",",\n".join(map(arr,tree)),"]",
      "def leafBook : Array (Array Int) := #[",",\n".join(map(arr,L)),"]",
      "def lowsBook : Array (Array Int) := #[",",\n".join(map(arr,G)),"]",
      "end A023393HighestPackedAtlas"]
body="\n".join(lean)+"\n"
metric['lean_data_bytes']=len(body.encode())
metric['lean_data_sha256']=hashlib.sha256(body.encode()).hexdigest()
print(json.dumps(dict(metrics=metric,data=body),separators=(',',':')))
