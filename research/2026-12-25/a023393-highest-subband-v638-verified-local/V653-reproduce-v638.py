"""Static emitter of an exported-module-mode local V599 proof and independent V559 type audit."""
from pathlib import Path
import hashlib
import json
import re
import sys

V599 = "9daa51c49274433f65ff65ebb6033ce7a5ef3c8858e534a44d7f3d92b5f386e0"
V559 = "14cd917c889af2cf96310ce07a0cea18d31c8c389e94abd51a61917622098390"
NS = "A023393V559IndependentTypeAudit"
M = b"def H3 : Prop :=\n"

def sha(x):
    return hashlib.sha256(x).hexdigest()

def literal(s):
    assert s.count(M)==1
    return s.split(M,1)[1].split(b"\n\n",1)[0]

def make(local, parent):
    l=Path(local).read_bytes(); p=Path(parent).read_bytes()
    assert len(l)==519862 and sha(l)==V599
    assert len(p)==2178 and sha(p)==V559
    lp=literal(l); pp=literal(p)
    assert lp==pp
    h,body=l.split(b"\n\n",1)
    rows=h.splitlines()
    assert len(rows)==36 and all(re.fullmatch(rb"import Mathlib(?:\.[A-Za-z0-9]+)+",line) for line in rows)
    hdr=b"module\n\n"+b"\n".join(b"public "+line for line in rows)+b"\n\npublic section\n\n"
    audit=("\n\nnamespace "+NS+"\n\ndef IndependentV559H3 : Prop :=\n").encode()+pp+("""
theorem identical_to_v559 :
    A023393FutureRegisteredLiteral.H3 = IndependentV559H3 := rfl

theorem independently_typed_solution : IndependentV559H3 :=
  OMA.solution

end """+NS+"\n\n"+
          "#print axioms "+NS+".identical_to_v559\n"+
          "#print axioms "+NS+".independently_typed_solution\n").encode()
    result=hdr+body+audit
    assert result[len(hdr):len(hdr)+len(body)]==body
    return result, {
        "bytes":len(result),"sha256":sha(result),"stableUnchangedV599BodySha256":sha(body),
        "exactV559H3BodyBytes":len(pp),"exactV559H3BodySha256":sha(pp),
        "literalBodiesByteIdentical":True,"parentSourceSha256":V559,"priorLocalSourceSha256":V599,
        "sourceScope":"Local module header variant only; unchanged V599 mathematical body and separately copied V559 literal-type audit. Not exact V602, not official V601.",
        "expectedAudits":["A023393CompleteHighestSlice.physical_highest_slice","OMA.solution",
                          NS+".identical_to_v559",NS+".independently_typed_solution"]}

V638_SHA = "698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"

def reconstruct(local_file, pending_parent_v559):
    v622, check = make(local_file,pending_parent_v559)
    assert check["sha256"]=="66034106d7da79ca587aaa7749f5eb9bd4ab82007b29afbf7fa80877faa3e3e4"
    marker=b"\n\npublic section\n\n"
    assert v622.count(marker)==1
    head, body=v622.split(marker,1)
    head+=b"\npublic import Mathlib.Logic.Function.Basic\nimport all Mathlib.Data.List.Sort\nimport all Mathlib.Logic.Function.Basic"
    rebuilt=head+b"\n\n"+body
    assert len(rebuilt)==521116 and sha(rebuilt)==V638_SHA
    blob=hashlib.sha1(f"blob {len(rebuilt)}\0".encode()+rebuilt).hexdigest()
    assert blob=="715a498fbafde03a8d4b0fa0596da722f5e78c69"
    assert sha(rebuilt.split(b"\n\n/-!",1)[1])=="1794c3088232c43d4104bf7e32b436f7d1ae8542dea9d4c6b3b1498b74c69781"
    return rebuilt, {"bytes":len(rebuilt),"sha256":sha(rebuilt),"gitBlob":blob,
                     "scope":"Byte-exact reproduction of accepted local V638 from exact V599 and V559; not official V601."}

if __name__=="__main__":
    src,manifest=reconstruct(*sys.argv[1:3])
    if len(sys.argv)==4:
        with Path(sys.argv[3]).open("xb") as f:
            f.write(src)
    else:
        assert len(sys.argv)==3
    print(json.dumps(manifest,sort_keys=True))
