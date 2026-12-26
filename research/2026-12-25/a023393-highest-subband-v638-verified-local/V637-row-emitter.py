"""Emit exact-data numeric V634 miniature and header-only local V635 variant."""
from pathlib import Path
import hashlib
import json
import re
import sys

OLD_SHA="d809f94f85bf88b4251e7c9ca149a4076a250d33f6b08b204291339c36ed591f"
MATH_SORT=b"public import Mathlib.Data.List.Sort"
MATH_UPD=b"public import all Mathlib.Logic.Function.Basic"
N="A023393RowVisibility"
A=("_private.A023393ExactRowV637.0."+N+".")
TESTS=("exposed_small_ops","addressed_cases","packed_low_zero","flat_six","corner_from_five_one")

def sha(x):return hashlib.sha256(x).hexdigest()

def cut(x,start,stop):
    assert x.count(start)==1, start
    tail=x.split(start,1)[1]
    assert stop in tail,stop
    return start+tail.split(stop,1)[0]

def frame(space,body,opens=""):
    return ("namespace "+space+"\n"+("open "+opens+"\n" if opens else "")+"\n").encode()+body.strip()+("\n\nend "+space+"\n\n").encode()

def build(path):
    old=Path(path).read_bytes()
    assert len(old)==520999 and sha(old)==OLD_SHA
    hdr,body=old.split(b"\n\n/-!",1)
    imps=re.findall(rb"(?m)^public import (Mathlib(?:\.[A-Za-z_0-9]+)+)\s*$",hdr)
    assert len(imps)==36 and hdr.count(MATH_SORT)==1 and MATH_UPD not in hdr
    new=hdr+b"\npublic import Mathlib.Logic.Function.Basic\nimport all Mathlib.Data.List.Sort\nimport all Mathlib.Logic.Function.Basic"
    full=new+b"\n\n/-!"+body
    assert full.split(b"\n\n/-!",1)[1]==body
    # Numeric definitions only. Keep exact implementations from V628.
    r=body.index(b"structure TickRow where"); s=body.index(b"theorem look_found",r)
    decl_tick=body[r:s]
    defs_chart=cut(body,b"abbrev Recipe := Int \xc3\x97 List Nat",b"def value (w : Nat")
    defs_samples=cut(body,b"def samples (lo hi : Nat",b"theorem all_choices")
    defs_eval=cut(body,b"structure RadialBox where",b"def recipe (weight")
    defs_good=cut(body,b"def goodPair (p : Nat)",b"def checkOne")
    fast1=cut(body,b"def atomFast (c : Int)",b"theorem atomFast_eq")
    fast2=cut(body,b"def directFast (b : Nat",b"theorem directFast_eq")
    walk1=cut(body,b"def tokens (p : Nat)",b"theorem select_valid")
    walk2=cut(body,b"def rawCost (w : Nat",b"theorem checked_flat")
    corners=cut(body,b"def supportFor (B : RadialBox)",b"theorem support_tracks_recipe")
    shape=cut(body,b"def shapeAtlas : List",b"def labels (a b c d")
    atlas=cut(body,b"def lowAtlas : List (Nat",b"\n\n")
    lows=cut(body,b"def lowsBook : Array (Array Int)",b"def trigAll")
    nlow=lows.count(b"\n#[")
    assert nlow==138
    tree=cut(body,b"def trigAll : A023393M5.TickTable",b"\nend A023393HighestPackedAtlas")
    packed=cut(body,b"def boxBook : Array (Array Nat",b"\ndef splitBook")
    rows=re.findall(rb"\(#\[[0-9,]+\],#\[[0-9,]+\]\)",packed)
    assert len(rows)==168
    flags=[]
    for i in range(8):
        tag=f"private def leafBlock{i} : Array (Array Int) := #[\n".encode()
        assert body.count(tag)==1
        t=body.split(tag,1)[1].split(b"\n\n",1)[0]
        rr=re.findall(rb"#\[[-0-9,]+\]",t)
        assert len(rr)==21,i
        flags+=rr
    get=lambda i:[int(x) for x in flags[i][2:-1].split(b",")]
    assert get(0)[0]==-1 and get(0)[6]==25265153 and get(5)[1]==-365569
    # Preserve exact chosen rows and full 138-entry low table, only remap leaf 5 to fixture index 1.
    fixed=b"def boxBook : Array (Array Nat \xc3\x97 Array Nat) := #["+rows[0]+b","+rows[5]+b"]\n\n"
    fixed+=b"private def leafBlock0 : Array (Array Int) := #["+flags[0]+b","+flags[5]+b"]\n"
    fixed+=b"def leafBlocks : Array (Array (Array Int)) := #[leafBlock0]\n\n"
    fixed+=lows.strip()+b"\n\n"+tree.strip()
    row=cut(body,b"def box (l : Nat) : RadialBox",b"theorem trig_ok")
    out=new+b"\n\n"
    out+=frame("A023393M5",decl_tick)
    out+=frame("A023393HighestChartCosts",defs_chart)
    out+=frame("A023393HighestCertificateCorners",defs_samples)
    out+=frame("A023393HighestIntegerEvaluator",defs_eval,"A023393M5")
    out+=frame("A023393HighestPackedSoundness",defs_good)
    out+=frame("A023393FastPackedGraph",fast1.strip()+b"\n\n"+fast2,"A023393HighestChartCosts")
    out+=frame("A023393SelectedEdgeWalk",walk1.strip()+b"\n\n"+walk2,
               "A023393HighestChartCosts A023393FastPackedGraph A023393HighestPackedSoundness")
    out+=frame("A023393SelectedCornerWalk",corners,
               "A023393M5 A023393HighestChartCosts A023393HighestIntegerEvaluator A023393HighestCertificateCorners A023393SelectedEdgeWalk")
    out+=frame("A023393SortedAtlas",shape.strip()+b"\n\n"+atlas)
    out+=frame("A023393HighestPackedAtlas",fixed)
    out+=frame("A023393UnifiedHighestAngular",row,
               "A023393M5 A023393SortedAtlas A023393HighestPackedAtlas A023393HighestIntegerEvaluator")
    out+=(f"namespace {N}\n"
        "open A023393UnifiedHighestAngular A023393HighestPackedAtlas\n\n"
        "theorem exposed_small_ops : ([3,1,2] : List Nat).insertionSort (fun a b => a \xe2\x89\xa4 b)=[1,2,3] \xe2\x88\xa7\n"
        "    Function.update (fun _ : Nat => (0 : Nat)) 1 7 1=7 := by decide +kernel\n"
        "theorem addressed_cases : flag 0 0=(-1:Int) \xe2\x88\xa7 flag 0 6=25265153 \xe2\x88\xa7\n"
        "    flag 1 1=(-365569:Int) \xe2\x88\xa7 lowsBook.size=138 := by decide +kernel\n"
        "theorem packed_low_zero : validRow 0 0=true := by decide +kernel\n"
        "theorem flat_six : validRow 0 6=true := by decide +kernel\n"
        "theorem corner_from_five_one : validRow 1 1=true := by decide +kernel\n\n"
        f"end {N}\n\n").encode("latin1")
    out+=("\n".join(f"#print axioms {N}.{k}" for k in TESTS)+"\n").encode()
    info={"priorV628":OLD_SHA,"priorHeaderBytes":len(hdr),"priorHeaderSha256":sha(hdr),
          "newHeaderBytes":len(new),"newHeaderSha256":sha(new),"unchangedFullProofBodySha256":sha(body),
          "oldHeader":hdr.decode(),"newHeader":new.decode(),
          "fixture":{"bytes":len(out),"sha256":sha(out),"expectedAudits":[A+x for x in TESTS]},
          "full":{"bytes":len(full),"sha256":sha(full)},
          "exactData":{"fullLowsBookSha256":sha(lows),"trigTreeSha256":sha(tree),
             "twoBoxRowSha256":[sha(rows[0]),sha(rows[5])],"twoFlagRowSha256":[sha(flags[0]),sha(flags[5])]},
          "rowRemapping":{"fixture 0":"original 0","fixture 1":"original 5"},
          "requiredForms":{"0.0":"packed negative top flag -1","0.6":"positive flat 25265153","1.1":"original 5.1 direct corner -365569"}}
    return out,full,info

if __name__=="__main__":
    x,y,m=build(sys.argv[1])
    if len(sys.argv)==4:
        mode=sys.argv[2]; name=Path(sys.argv[3])
        assert name.name=={"fixture":"A023393ExactRowV637.lean","full":"A023393HighestBandV638.lean"}[mode]
        with name.open("xb") as f:
            f.write({"fixture":x,"full":y}[mode])
    else:
        assert len(sys.argv)==2
    print(json.dumps(m,ensure_ascii=False,sort_keys=True))
