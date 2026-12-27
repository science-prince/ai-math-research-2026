import json,re,pathlib
from fractions import Fraction
s=pathlib.Path("SquareGridLagrange55.lean").read_text()
j=json.loads(pathlib.Path("SquareGridCatalogue55.json").read_text())
D=int(re.search(r"def labelDenom : Int := (\d+)",s)[1])
def arr(name,nextname):
 z=s.split("def "+name+" : Array Q4 := #[",1)[1].split("def "+nextname,1)[0]
 return [list(map(int,re.findall(r"-?\d+",x))) for x in re.findall(r"⟨([^⟩]+)⟩",z)]
A,B=arr("rows","cols"),arr("cols","cellTable")
def convert(a):return [list(map(int,[Fraction(x)*D**2 for x in (["0"]*(5-len(r))+r)])) for r in a]
assert all(len(r)==5 for r in A+B)
assert A==convert(j["A"]) and B==convert(j["B"])
z=s.split("def cellTable : Array (Array Cell) := #[",1)[1].split("def row (",1)[0]
tab=re.findall(r"\.(present)\s*⟨([^⟩]+)⟩|\.(absent)\s*(\d+)",z)
assert len(tab)==3025
for i in range(55):
 for k in range(55):
  p,q,n,t=tab[i*55+k]; coeff=[a+b for a,b in zip(A[i],B[k])]
  if p:
   x,y,w=map(int,re.findall(r"-?\d+",q))
   assert coeff==[x*x,2*x*y,y*y+2*x*w,2*y*w,w*w] and j["matrix"][i][k]=='1'
  else:
   m=int(t);v=0
   for c in coeff:v=v*m+c
   assert v%11 not in {r*r%11 for r in range(11)} and j["matrix"][i][k]=='.'
print("exact labels matched; 346 square identities, 2679 integral mod11 nonresidues")
