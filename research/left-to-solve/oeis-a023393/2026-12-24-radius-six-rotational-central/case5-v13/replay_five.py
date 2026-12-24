import base64,gzip,sys,re,json,time
from collections import Counter
def decode(src):
 return b"".join(gzip.decompress(base64.b64decode(x)) for x in src).decode()
src=open(sys.argv[1],encoding='utf8').read()
pattern=r"^def table5 : TickTable := (.*)$"
rows=[tuple(map(int,x)) for x in re.findall(r"⟨(\d+),(\d+),(\d+)⟩",re.search(pattern,src,re.M)[1])]
assert len(set((a,b) for a,b,_ in rows))==len(rows)
T={(a,b):k for a,b,k in rows};D=10**15;P=3141592654
for a,b,k in rows:
 y=k*P;x=a*b
 assert 0<a<=b and 0<k<=10**6
 assert 360*D**6*(b-a)**2+360*D**4*y*y*x+y**6*x<=360*D**6*4000000+30*D**2*y**4*x
S={name:code for name,code in re.findall(r"^def (uB[lr]*) : Tree := (.*)$",src,re.M)}
C=Counter()
def parse(s):
 t=re.findall(r"\.[a-z]+|-?\d+|uB[lr]*|[\[\]\(\)]",s)
 k=0
 def lex():
  nonlocal k
  y=t[k];k+=1;return y
 def arr():
  assert lex()=="["
  r=[]
  while t[k]!="]":r.append(int(lex()))
  assert lex()=="]";return r
 def exp():
  v=lex()
  if v=="(":
   a=exp();assert lex()==")";return a
  if v.startswith("uB"):return parse(S[v])
  if v==".radial":return [0]
  if v==".split":return [1,int(lex()),int(lex()),exp(),exp()]
  if v==".assign":return [2,int(lex()),int(lex()),arr(),arr()]
  raise ValueError(v)
 ans=exp();assert k==len(t);return ans
start_time=time.monotonic()
Q=parse("uB")
def search(a,L,H):
 C["nodes"]+=1
 if a[0]==0:
  assert H[0]**2+H[1]**2<4000000
  C["radii"]+=1; return
 if a[0]==1:
  _,i,p,ls,rs=a
  assert 0<=i<len(L)
  search(ls,L,[min(x,p) if j<=i else x for j,x in enumerate(H)])
  search(rs,[max(x,p) if j>=i else x for j,x in enumerate(L)],H)
  return
 _,s,n,u,v=a;n+=2
 C["assignment"]+=1
 assert 0<=s<=s+n<=len(L) and len(u)==n==len(v) and sum(u)+sum(v)>1000000
 for i in range(n):
  for j in range(n):
   if i==j:continue
   ii,jj=sorted([i+s,j+s])
   assert u[i]+v[j]<=min(T.get((L[ii],H[jj]),0),T.get((min(H[ii],H[jj]),H[jj]),0))
   C["comparisons"]+=1
search(Q,[1000]*9+[5013]*5,[4216]*9+[5013]*5)
print(json.dumps(dict(C,rows=len(rows),seconds=time.monotonic()-start_time,nonoverlap_assertions=True)))
