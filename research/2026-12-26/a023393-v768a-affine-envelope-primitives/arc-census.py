from pathlib import Path
import hashlib,json
p=Path("lts-research-recovery/20261226-deeper-v766-complete-affine-bridge/independent-affine-actual.json")
b=p.read_bytes();assert hashlib.sha256(b).hexdigest()=="27a5cec002cc6126d85114fb8dc6910c14903f8fa01b7b5d9ac780a27d359101"
x=json.loads(b);c={};exact=[]
for y in x["results"]:
 if y["status"]=="empty":continue
 assert y["status"]=="closed"
 d=y["result"]
 for u,v,k,line,w,tag in d["arcs"]:
  c[tag]=c.get(tag,0)+1
  i,j=sorted((u,v))
  if tag=="low-square":
   assert i<2 and 2<=j<6 and k=="ordinary"
   p=d["fitHi"][i]**2
   q=d["fitLo"][j]**2-4000000
   assert p<=q
   exact.append(dict(key=y["key"],priorPath=y["path"],affineLeaf=y["leaf"],orderedEdge=[u,v],pUpper=p,mediumSquareMinusFour=q,margin=q-p))
  if tag=="raw-stable":
   assert i>=2
assert c=={"acute-polygon":36,"low-square":152,"zero":9,"raw-stable":388}
print(json.dumps({"classifiedArcs":c,"strongerLowSquareRows":exact,"minimumLowSquareMarginMilliscaleSquared":min(x["margin"] for x in exact)},sort_keys=True,separators=(",",":")))
