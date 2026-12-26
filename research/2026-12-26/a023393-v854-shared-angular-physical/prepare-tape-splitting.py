from pathlib import Path
import json,hashlib
R=Path("lts-research-recovery")
Q=R/"20261226-deeper-v842-kernel-tapes"; D=R/"20261226-deeper-v820-kernel-compact-trees"
prefix=(Q/"prepare-tape-lean-samples.py").read_text().split("keys=sorted(tapes")[0]
ns={};exec(compile(prefix,"stream-base","exec"),ns)
tapes,cells=ns["tapes"],ns["cells"]
HEAD=ns["HEAD"].replace("import V842BoxFourteen","import V845TapeSplitJoin")
mkB=ns["mkB"]
threshold=2200
T=1000000
def new_make(key):
 raw=ns["make"](key)
 text=tapes[key][0]
 if len(text)<=threshold:return raw
 c=cells[key];perm=[7,0,1,2,3,4,5,6]
 W=[[c["gate"][i][j] for j in perm] for i in perm]
 def cost(p,path):
  return sum((0 if i==j else W[p[i]][p[j]]-(T if j<i else 0))
      for i,j in zip(path,path[1:]+path[:1]))
 def number(i):
  assert i<len(text),(key,i)
  return ord(text[i])-65
 def parse_path(i):
  k=number(i)
  a=[number(j) for j in range(i+1,i+k+1)]
  return a,i+k+1
 def insert(p,j,x):return p[:j]+[x]+p[j:]
 def read(i,p,todo):
  start=i;k=number(i);i+=1
  if k==0:
   path,i=parse_path(i)
   assert path and cost(p,path)>0,(key,p,path)
   return dict(p=p,todo=todo,cut=path,span=(start,i)),i
  assert todo
  x=todo[0];cuts=[]
  for _ in range(k-1):
   z,i=parse_path(i);cuts.append(z)
  kids=[]
  for j in range(1,len(p)+1):
   q=insert(p,j,x)
   good=None
   for t in cuts:
    z=[j]+[u+(u>=j) for u in t]
    if cost(q,z)>0:
     good=z;break
   if good is not None:
    kids.append(dict(p=q,todo=todo[1:],cut=good))
   else:
    child,i=read(i,q,todo[1:]);kids.append(child)
  return dict(p=p,todo=todo,children=kids,span=(start,i)),i
 tree,i=read(0,[0,7,0,0,0,0,0,0],[6,5,4,3,2,1])
 assert i==len(text),(key,i,len(text))
 lemmas=[];counts=[0,0,0,0]
 def do(node,name):
  p=node["p"][1:];t=node["todo"]
  header=("theorem" if name=="part" else "private theorem")+f" {name} : Part W 1000000 0 {t} {p} := by"
  if "cut" in node:
   counts[0]+=1
   lemmas.extend([header,f"  apply A023393LowTape.part_of_cut (path:={node['cut']})","  decide +kernel",""])
   return
  j,k=node["span"]
  if k-j<=threshold:
   counts[1]+=1
   counts[3]=max(counts[3],k-j)
   textpart=text[j:k];strs=json.dumps([textpart[i:i+320]for i in range(0,len(textpart),320)])
   lemmas.extend([header,
    f"  apply A023393LowTape.compactCheck_sound W 1000000 0 8 {p} {t}",
    f"    (({strs}:List String).flatMap decode) []",
    "  decide +kernel",""])
   return
  counts[2]+=1
  refs=[]
  for i,x in enumerate(node["children"]):
   n=f"{name}N{i}";do(x,n);refs.append(n)
  lemmas.extend([header,f"  apply A023393LowTape.part_insert_fin (x:={t[0]})","  intro i","  fin_cases i"])
  lemmas.extend("  · exact "+n for n in refs)
  lemmas.append("")
 do(tree,"part")
 assert counts[2]>=1
 first=raw.index("def tape : List String")
 end=raw.index("theorem terminal",first)
 result=raw[:first]+"\n".join(lemmas)+"\n"+raw[end:]
 return result
def write(name,keys):
 s=HEAD+"\n".join(new_make(a)for a in keys)+"\nend A023393LowCert14\n"
 if len(keys)<=2:
  s+="\n".join(f"#print axioms A023393LowCert14.Leaf{k[0]}N{k[1]}.terminal" for k in keys)+"\n"
 p=D/(name+".lean")
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
 return {"name":name,"paths":keys,"bytes":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest(),"tapeBytes":sum(len(tapes[k][0])for k in keys)}
keys=sorted(tapes,key=lambda k:len(tapes[k][0]))
if __name__=="__main__":
 out=[write("V845LargestTapeSplit",[keys[-1]]),write("V845MediumTapeSplit",[keys[len(keys)*9//10]])]
 (Q/"V845-SAMPLE-PLAN.json").write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
 print(json.dumps(out,sort_keys=True))

