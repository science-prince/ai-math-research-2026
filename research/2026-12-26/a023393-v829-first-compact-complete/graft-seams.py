import json,os,sys,subprocess,time
from hashlib import sha256
from pathlib import Path
P=Path("lts-research-recovery").resolve()
D=P/"20261226-deeper-v819-uniform-compact-probe"
G=P/"20261226-deeper-v820-kernel-compact-trees/verify-and-generate.py"
ns={}
exec(G.read_text().split("ledger=[]")[0],ns)
initial,norm,charts=map(ns.get,("initial","norm","chart"))
cpu=str(min(os.sched_getaffinity(0)))
def edges(t):
 if t[0]==-1:
  vs=[t[1]]+t[2::2]
  return list(zip(vs,vs[1:]))
 e=[]
 for s in t[1:]:
  e.extend([(s[0],s[1])] if len(s)==3 else [(s[0],s[1]),(s[1],s[2])])
 return e
def sizes(t):
 if t[0]==-2:
  a=sizes(t[3]);b=sizes(t[4])
  return [a[0]+b[0]+1,a[1]+b[1],a[2]+b[2],a[3]+b[3]]
 if t[0]==-3:return [1,0,0,1]
 return [1,1,int(t[0]==-4),0]
def search(band,key,L,U):
 cmd=['nice','-n','19','taskset','-c',cpu,'timeout','12s',str(D/'search-grouped-local-box'),
      str(band),'2400',str(key),*map(str,(*L,*U))]
 with (D/'charts.txt').open('rb') as h:
  p=subprocess.run(cmd,stdin=h,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
 if p.returncode:return None
 v=json.loads(p.stdout)
 assert v['key']==[1,key%36]
 return v
def graft(band,key,t,L,U,changes,stable):
 c=t[0]
 L,U=norm(L,U)
 if c==-2:
  _,i,k,l,r=t
  A=U[:];B=L[:]
  A[i]=B[i]=k
  return [-2,i,k,graft(band,key,l,L,A,changes,stable),graft(band,key,r,B,U,changes,stable)]
 assert c in (-1,-4)
 e=edges(t)
 ref=charts[(key+1)%36];to=charts[key%36]
 assert all(z in ref and z in to for z in e)
 a=sum(ref[z]for z in e);b=sum(to[z]for z in e)
 if a==b:stable[0]+=1;return t
 assert any(z in ((1,6),(6,1))for z in e)
 start=time.perf_counter()
 replacement=search(band,key,L,U)
 if replacement is None or replacement["stat"][3]:
  changes.append(dict(lo=L,hi=U,reason="time or residual",elapsed=round(time.perf_counter()-start,6)))
  return [-3,L,U]
 changes.append(dict(lo=L,hi=U,closedLeaves=replacement["stat"][1],elapsed=round(time.perf_counter()-start,6)))
 return replacement["tree"]
for band in (1,0):
 for key in (64,70):
  p=D/f"grouped-{band}-{key+1}.json";data=p.read_bytes();old=json.loads(data)
  changes=[];stable=[0]
  t=graft(band,key,old["tree"],*initial(band,1),changes,stable)
  nodes,leaf,mixed,unknown=sizes(t)
  obj=dict(key=[1,key%36],tree=t,stat=[nodes,leaf,0,unknown,mixed,0,0],
       sharesWith=key+1,originalLateSHA256=sha256(data).hexdigest(),stableLeaves=stable[0],grafts=changes)
  (D/f"grafted-{band}-{key}.json").write_text(json.dumps(obj,sort_keys=True,separators=(",",":"))+"\n")
  print(band,key,"stableLeaves",stable[0],"changes",len(changes),"newLeaves",leaf,"unresolved",unknown,flush=True)
