from pathlib import Path
import re,json
R=Path("lts-research-recovery");D=R/"20261226-deeper-v820-kernel-compact-trees"
q=(D/"V846TapeProof0000.lean").read_text().split("theorem partN0",1)[0]
p=(D/"V846TapeProof0000.lean").read_text().split("theorem partN2N4",1)[1].split("theorem partN2N5",1)[0]
t=''.join(re.findall(r'"([A-P]+)"',p));assert 600<len(t)<750,len(t)
pre=q+"theorem partN2N4"+p
ns="end Leaf3440N3\nend A023393LowCert14\n#print axioms A023393LowCert14.Leaf3440N3.partN2N4\n"
root=[0,7,0,6,0,5,0,0,0,0]
m=json.loads(re.search(r"def M : List \(List Nat\) := (\[\[.*\]\])",q).group(1))
def score(p,path):
 return sum(m[p[i]][p[j]]-(1000000 if j<i else 0)for i,j in zip(path,path[1:]+path[:1])if i!=j)
def path(i):
 k=ord(t[i])-65
 return [ord(x)-65 for x in t[i+1:i+1+k]],i+1+k
def rec(p,x,k):
 a=ord(t[k])-65;k+=1
 if a==0:
  q,k=path(k)
  return f"(.cut {q})",k
 cuts=[]
 for _ in range(a-1):
  u,k=path(k);cuts.append(u)
 kids=[]
 for j in range(1,len(p)+1):
  b=p[:j]+[x]+p[j:]
  if any(score(b,[j]+[z+(z>=j)for z in a])>0 for a in cuts):continue
  c,k=rec(b,x-1,k);kids.append(f"({j-1}, {c})")
 return f"(.split {x} {cuts} [{', '.join(kids)}])",k
node,i=rec(root,4,0);assert i==len(t),(i,len(t))
def save(name,s):
 p=(D/(name+".lean"))
 if p.exists():assert p.read_text()==s,p
 else:p.write_text(s)
plain=re.sub(r'\(\(\[.*\]:List String\)\.flatMap decode\)',str([ord(x)-65 for x in t]),pre)
assert plain!=pre
save("V849DirectIntList",plain+ns)
save("V849RflIntList",plain.replace("decide +kernel","rfl")+ns)
save("V849RflString",pre.replace("decide +kernel","rfl")+ns)
s=q+"theorem partN2N4"+p.split(" := by")[0]+f" := by\n  apply V815A023393PriorGapCert.check_sound W 1000000 0 8 {root[1:]} [4,3,2,1]\n    {node}\n  decide +kernel\n"
save("V849NodeLiteral",s+ns)
print("four equality-check samples from exact V846 subproof",len(t))

