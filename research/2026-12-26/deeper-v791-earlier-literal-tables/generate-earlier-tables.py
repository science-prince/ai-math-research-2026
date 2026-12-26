
from pathlib import Path
import json,sys,hashlib
P=Path('lts-research-recovery/20261226-deeper-v790-early-corpus-transport')
q=(P/'early-corpus-exact.json').read_bytes()
J=json.loads(q)
assert J['facts']['cells']==62 and len(J['rows'])==len(J['boxes'])==62
def integer(x):return str(x) if x>=0 else f'({x})'
def R(a):return '⟨'+','.join(a)+'⟩'
def A(xs):return '#['+','.join(map(integer,xs))+']'
def L(xs):return '['+','.join(xs)+']'
def step(e):return R([str(e[0]),str(e[1]),str(e[2]).lower(),A(e[3]),integer(e[4])])
def walk(w):return R([str(w[0]),L(step(e)for e in w[1])])
def row(t):return R([integer(t[0]),A(t[1]),integer(t[2])])
def cert(c):
 dom=R([A(c['linear']),integer(c['constant']),integer(c['denom']),L(row(t)for t in c['domain'])])
 return R([dom,L(walk(w)for w in c['walks'])])
def checks(rows,T,test,size,name,fmt):
 sect=[];blocks=[]
 for k,mi in enumerate(range(0,len(rows),size)):
  n='block'+str(k);blocks.append(n)
  sect.append(f'def {n} : List {T} := [\n  '+',\n  '.join(map(fmt,rows[mi:mi+size]))+']')
  sect.append(f'set_option maxRecDepth 22500 in\nset_option maxHeartbeats 2500000 in\n'
       f'private theorem {n}_checked : {n}.all {test}=true := by decide +kernel')
 sect.append('def groups : List (List '+T+') := '+L(blocks))
 sect.append('def table : List '+T+' := groups.flatten')
 sect.append(f'private theorem checks : groups.all (fun g=>g.all {test})=true := by\n'
    '  simp only [groups,List.all_cons,List.all_nil,Bool.and_self,'+','.join(n+'_checked' for n in blocks)+']')
 sect.append(f'theorem {name} : table.all {test}=true := A023393ExactArcEndpoints.valid_flatten checks')
 sect.append(f'theorem count : table.length={len(rows)} := by decide +kernel')
 return '\n\n'.join(sect)+'\n'
def certfile():
 return 'import V788Physical\nimport V788GeometryA\n\nnamespace A023393EarlierStructure\nopen A023393FinalLiteralCertificates A023393LiteralCover\n'+checks(J['rows'],'LiteralLeaf','leafVerified',3,'exact_earlier_certificates',cert)+r"""
def boxes : Array RadiusBox := #[
"""+',\n'.join('fromArrays '+A(r['lower'])+' '+A(r['upper'])for r in J['boxes'])+r"""]
def chartKey : Array Nat := #[
"""+','.join(str(r['chartClass'])for r in J['boxes'])+r"""]
def registeredRoots : List (Nat×Nat×Nat×Nat) := [
"""+',\n'.join('('+','.join(map(str,[b['box'],*b['seed']]))+')' for b in J['boxes'])+r"""]
theorem expected_quota : registeredRoots.length=62 ∧ boxes.size=62 ∧ chartKey.size=62 :=
  by decide +kernel

theorem actual_census :
    (table.flatMap (fun c=>c.arcs.flatMap (·.steps))).length=904 ∧
    (table.flatMap (·.arcs)).length=157 ∧ (table.flatMap (·.geometry.terms)).length=350 := by decide +kernel

end A023393EarlierStructure
#print axioms A023393EarlierStructure.exact_earlier_certificates
#print axioms A023393EarlierStructure.actual_census
"""
def arcfile(k):
 i=J['arcTypes'].index(k)
 ident=('Raw','Log','Acute','Zero','Flat')[i]
 src=('A023393RawArcInstantiation','A023393LiteralSquareLog','A023393LiteralAcute','A023393LiteralAcute','A023393EarlierFlat')[i]
 T=('RawArc','Arc','Arc','ZeroArc','Arc')[i]
 bh=('rawOK','arcOK','good','zeroOK','flatOK')[i]
 size=(12,9,6,6,6)[i]
 return 'import '+('V790FlatCore' if i==4 else 'V788GeometryB')+'\n\nnamespace A023393Earlier'+ident+'\nopen '+src+'\n'+checks(J['arcRows'][i],T,bh,size,'exact_earlier_arcs',lambda a:R(map(integer,a)))+'end A023393Earlier'+ident+'\n#print axioms A023393Earlier'+ident+'.exact_earlier_arcs\n#print axioms A023393Earlier'+ident+'.count\n'
t=sys.argv[1]
print(certfile() if t=='geometry' else arcfile(t),end='')
