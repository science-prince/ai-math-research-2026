import base64,gzip,hashlib,json,re,resource,sys
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
J=json.load(sys.stdin)
def raw(k,h):
    s=gzip.decompress(base64.b64decode(J[k]))
    assert hashlib.sha256(s).hexdigest()==h
    return s
A=raw("atlas","22af49875dad0a6f67954d95d376aab9897d2b8131c39e9a15985011f6592eb7").decode()
C=json.loads(raw("cuts","c14da0d71aa68556f8c9b0d1ced7d076f9c16b49536008f65728bdbfd7914d1f"))
M=raw("trig","8115efcbf535cfc9f3473289174c63c762f33dc0d6960acd227aefd1a410224f").decode()
source=[tuple(map(int,m)) for m in re.findall(r"\.node ⟨(\d+),(\d+),(\d+)⟩",M)]
assert len(source)==450
s=A.index("def leafBook")
t=A.index("def lowsBook")
L=[[int(n) for n in re.findall(r"-?\d+",z)] for z in A[s:t].splitlines()[1:-1]]
G=[[int(n) for n in re.findall(r"-?\d+",z)] for z in A[t:].splitlines()[1:-2]]
assert len(L)==168 and all(len(q)==18 for q in L)
assert len(G)==138 and all(len(q)==12 for q in G)
assert len(C["cuts"])==1644 and not C["failures"]
for l,i,code,flat,corner in C["cuts"]:
    assert L[l][i]==0
    assert code>138 and corner>0
    L[l][i]=code if flat>0 else -code
assert all(all(v!=0 for v in r) for r in L)
table={}
for a,b,k in source+[tuple(v) for v in C["positive_trig_rows"]]:
    assert 0<a<=b and 0<k<=1000000
    D=10**15;y=k*3141592654
    assert 360*D**6*(b-a)**2+360*D**4*y*y*a*b+y**6*a*b<=360*D**6*4000000+30*D*D*y**4*a*b
    table[a,b]=max(k,table.get((a,b),0))
def mk(T):
    if not T:return ".empty"
    m=len(T)//2
    (a,b),k=T[m]
    l=mk(T[:m]);r=mk(T[m+1:])
    if l!=".empty":l=f"({l})"
    if r!=".empty":r=f"({r})"
    return f".node ⟨{a},{b},{k}⟩ {l} {r}"
TR="def trigAll : A023393M5.TickTable := "+mk(sorted(table.items()))+"\n"
def arr(xs):return "#["+",".join(map(str,xs))+"]"
B=A[:s]+"def leafBook : Array (Array Int) := #[\n"+",\n".join(map(arr,L))+"]\n"+A[t:]
B=B.replace("end A023393HighestPackedAtlas",TR+"end A023393HighestPackedAtlas")
def kinds(z):
    if z>0:return 1,0
    if -z>138:return 0,1
    g=G[-z-1]
    return sum(v>0 for v in g),sum(v<0 for v in g)
counts=[]
for l,row in enumerate(L):
    cs=[kinds(e) for e in row]
    counts.append([l,sum(a for a,b in cs),sum(b for a,b in cs)])
assert sum(a for i,a,b in counts)==7516 and sum(b for i,a,b in counts)==403
m=dict(lean_bytes=len(B.encode()),lean_sha256=hashlib.sha256(B.encode()).hexdigest(),trig_rows=len(table),
       old_cycles=6275,fixed_adjacency=1644,flat=7516,corner=403,full_leaf_rows=3024,
       max_flat=max(counts,key=lambda r:r[1]),max_corner=max(counts,key=lambda r:r[2]),
       max_total=max(counts,key=lambda r:sum(r[1:])),controls=counts[:4])
print(json.dumps(dict(metrics=m,data=B,counts=counts),separators=(',',':')))
