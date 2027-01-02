import difflib, hashlib, json, re, sys
from fractions import Fraction
z=json.load(sys.stdin); old=z["old"]; new=z["new"]; ep=z["endpoints"]
imp=lambda v:re.findall(r"(?m)^import\s+([^\s]+)$",v)
aud=lambda v:re.findall(r"(?m)^#print axioms ([^\s]+)$",v)
def public_statements(v):
    v=v.split("namespace Cubic645GeometryBudget\n",1)[1]
    return dict(re.findall(r"(?ms)^theorem ([A-Za-z0-9_]+)(.+?) := by",v))
assert imp(old)==imp(new) and aud(old)==aud(new) and len(aud(new))==5
assert public_statements(old)==public_statements(new) and len(public_statements(new))==5
def suffix(v):return v[v.index("theorem first_radius_scale "):]
assert suffix(old)==suffix(new)
assert "def sNum : Nat := 573*12045+6*5000" in ep and "def sDen : Nat := 5000*12045" in ep
assert "def wNum : Nat := 53*sDen*6469+8*sNum*1000" in ep and "def wDen : Nat := 8*sDen*6469" in ep
assert "def widthCap : ℝ := (c0/2)*(r0+sp/x0)" in new
assert new.count("field_simp") == 2 and "grind only" not in new
def sha(a): return hashlib.sha256(a.encode()).hexdigest()
print("SOURCE_V3",len(old.encode()),sha(old))
print("SOURCE_V4",len(new.encode()),sha(new))
print("MATHLIB_IMPORTS_UNCHANGED",len(imp(new)),"EXPORTED_STATEMENTS_UNCHANGED",len(public_statements(new)),
      "AUDITS_UNCHANGED",len(aud(new)),"ENTIRE_FIRST_RADIUS_ERROR_DEBT_SUFFIX_UNCHANGED",suffix(old)==suffix(new))
sn,sd=573*12045+6*5000,5000*12045
wn,wd=53*sd*6469+8*sn*1000,8*sd*6469
num,den=7909*wn,2000*wd
s=Fraction(573,5000)+Fraction(6,12045)
W=Fraction(7909,2000)*(Fraction(53,8)+s/Fraction(6469,1000))
assert s == Fraction(sn,sd) and W == Fraction(num,den)
import math
E=sum((Fraction(3269,1000)**j)/math.factorial(j) for j in range(26))
assert W<E
print("EXACT_FRACTION_CHECK",str(W),"< EXP_TAYLOR_25",E.numerator,E.denominator)
print("EXACT_POS_DEN",sd,wd,den)
print("NOT A MATHLIB ELABORATION CHECK")
print("=== DIFF ===")
print(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='GeometryBudget.V3.FAILED',tofile='GeometryBudget.V4.UNRUN')))
