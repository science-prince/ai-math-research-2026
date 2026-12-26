
import sys,json,collections
A=json.loads(sys.argv[1]);W=A['W'];root=A['root'];P=A['seed'];G=A['I'];T=1000000
node=paths=gaps=rejects=leaves=0;min_contact=T;ranks=collections.Counter()
for x in range(9):
 for y in range(9):
  assert W[x][y]==(T-G['up'] if x==7 and y==8 else G['W'][x%8][y%8])
def e(P,a,b):return 0 if a==b else W[P[a]][P[b]]-(T if a>b else 0)
def walk(P,x,l):
 c=0
 for y in l:
  c+=e(P,x,y);x=y
 return x,c
def pathCheck(P,a,b,seq):
 assert seq['a']==a and seq['b']==b
 assert all(0<=q<len(P) for q in seq['tail'])
 z,c=walk(P,a,seq['tail']);assert z==b and c==seq['cost']
 return c
def visit(B,P,R):
 global node,paths,gaps,rejects,leaves,min_contact
 node+=1
 if B[0]=='B':
  assert not R and len(P)==14
  l=B[1];i=l['rank'];ranks[i]+=1;k=P.index(i+1)
  assert i in (2,3)
  opt=G['opt'][i]
  jj=lambda x:(x%8-1)%8
  expected={j for j,x in enumerate(P) if opt[jj(x)]>=0}
  found=set()
  for r in l['rejects']:
   j=r['y'];v=jj(P[j])
   assert j in expected and j not in found and r['j']==v and r['u']==opt[v]
   found.add(j)
   a,b=sorted([k,j]);u=r['u']
   h=pathCheck(P,a,b,r['path1'])-u
   h2=pathCheck(P,b,a,r['path2'])-(u-T)
   assert min(h,h2)>0
   min_contact=min(min_contact,h,h2)
  assert expected==found
  rejects+=len(found);leaves+=1
  return
 tag,x,cut,child=B;assert tag=='S' and x in R;paths+=len(cut)
 N=R.copy();N.remove(x)
 Y=dict(child);assert len(Y)==len(child)
 for i in range(1,len(P)+1):
  q=P[:i]+[x]+P[i:]
  yes=False
  for z in cut:
   _,gain=walk(q,i,[u+(u>=i) for u in z]+[i])
   yes=yes or gain>0
  if yes:gaps+=1
  else:visit(Y[i-1],q,N)
visit(root,P,list(range(1,7)))
print(json.dumps({'checked_nodes':node,'local_positive_paths':paths,'insertion_gaps_closed':gaps,'blocker_positions':rejects,'pinned_orders':leaves,'blocked_ranks':dict(ranks),'min_contact_margin':min_contact}))
