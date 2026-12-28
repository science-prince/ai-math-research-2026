"""Split a frozen accepted Lean proof into local replay modules at closed sections.

Only module names/imports, final declaration name, and unique private helpers
referenced by a later chunk are changed. The final axiom audit is mandatory.
These are diagnostic/replay modules, not the single official submission file.
"""
import bisect
import hashlib
import re
from pathlib import Path

def mask_comments(s):
    out = list(s)
    i = 0
    while i < len(s):
        if s.startswith("--", i):
            end = s.find("\n", i)
            if end < 0:
                end = len(s)
            for j in range(i, end):
                out[j] = " "
            i = end
        elif s.startswith("/-", i):
            first, depth = i, 1
            i += 2
            while i < len(s) and depth:
                if s.startswith("/-", i):
                    depth += 1
                    i += 2
                elif s.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unclosed comment")
            for j in range(first, i):
                if out[j] != "\n":
                    out[j] = " "
        elif s[i] == '"':
            # Preserve strings, whose comment-shaped text is not a comment.
            i += 1
            while i < len(s):
                if s[i] == "\\":
                    i += 2
                elif s[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            i += 1
    return "".join(out)

def split_legacy(raw: str, leaf: int, max_bytes: int=125000):
    import_group = re.match(r'\A(?:import [^\n]+\n)+', raw)
    if not import_group or raw.count("theorem OMA.solution") != 1:
        raise ValueError("Unexpected accepted proof header")
    imports = import_group[0]
    body = raw[import_group.end():].replace("theorem OMA.solution", "theorem solution", 1)
    shown = mask_comments(body)
    words = re.compile(r"(?<![\w'])([\w']+)(?![\w'])")
    rawlines=body.splitlines(keepends=True)
    shownlines=shown.splitlines(keepends=True)
    assert len(rawlines)==len(shownlines)
    scopes=[];alltop=[];opens=[];decls=[];offset=[0]
    for i,(ln,vis) in enumerate(zip(rawlines, shownlines)):
        offset.append(offset[-1]+len(ln.encode()))
        plain=vis.strip()
        if not scopes:
            if plain=="section":
                alltop.append(i)
            if plain.startswith(("open ","set_option ")) and not plain.endswith(" in"):
                opens.append((i,ln))
        q=re.fullmatch(r"namespace\s+(\S+)",plain)
        if q:
            scopes.append(("namespace",q[1]))
            continue
        if re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+[^\s]+)?",plain):
            scopes.append(("section",""))
            continue
        if re.fullmatch(r"end(?:\s+[^\s]+)?",plain):
            if not scopes:
                raise ValueError(f"Unexpected end at {i+1}")
            scopes.pop()
            continue
        q=re.match(r"^\s*(?:(?:private|protected|noncomputable|local|scoped|partial|nonrec)\s+)*(?:theorem|lemma|def|abbrev|structure|instance|inductive)\s+([^\s:{(]+)",vis)
        if q:
            name=q[1]
            fq=".".join([v for k,v in scopes if k=="namespace"]+[name])
            private=re.match(r"^\s*private\s+",vis) is not None
            decls.append((i,name,fq,private))
    if scopes:
        raise ValueError(f"Unclosed scopes: {scopes}")
    cuts=[0]
    while offset[-1]-offset[cuts[-1]]>max_bytes:
        opts=[n for n in alltop if cuts[-1]<n and 62000<=offset[n]-offset[cuts[-1]]<=max_bytes]
        if not opts:
            raise ValueError("No safe section boundary")
        cuts.append(opts[-1])
    cuts.append(len(rawlines))
    exposed=[]
    # Leave private declarations byte-exact; refuse a cut if lexical evidence
    # shows a possible later use. A second compile independently checks this.
    for i,name,fq,private in decls:
        c=cuts[bisect.bisect_right(cuts,i)]
        if private and c<len(shownlines) and re.search(r"(?<![\w'])"+re.escape(name)+r"(?![\w'])","".join(shownlines[c:])):
            raise ValueError(f"Private cross-cut reference candidate: {fq}")
    if "".join(rawlines)!=body:
        raise ValueError("Body reconstruction mismatch")
    result=[]
    for j,(a,b) in enumerate(zip(cuts,cuts[1:]),1):
        name=f"RoomInput{leaf}Step{j:02d}" if j<len(cuts)-1 else f"RoomInput{leaf}"
        prev="" if not result else f"import {result[-1][0]}\n"
        root=f"namespace Wider70CachedLeaf{leaf}\n"
        p="".join(ln for i,ln in opens if i<a)
        out=imports+prev+"\n"+root+p+"\n"+"".join(rawlines[a:b])+f"\nend Wider70CachedLeaf{leaf}\n"
        result.append((name,out))
    return result,exposed

ACCEPTED_INPUTS = {
    1: (517504, '120490a1f982746f4181e2f933a18e13c113f5df676de38a3c2573090853acbb'),
    2: (512546, '4d340af35a33c81045c6d18180b6b0562488d951e726059bc8233985925f9439'),
    3: (413917, 'f6b7db2b5e8a0719d683789276424ef03eb9399db967f249e07caae8d99de5d4'),
    4: (488712, '01284ee30f48848bb01177d31ecf272ee5a3f5ba473ac895ce1bcb1c2d2b3f9e'),
}

def checked_raw(blob, leaf):
    n, sha=ACCEPTED_INPUTS[leaf]
    if len(blob)!=n or hashlib.sha256(blob).hexdigest()!=sha:
        raise ValueError(f"H{leaf} source does not match the accepted input")
    return blob.decode()

def unsplit_legacy(raw: str, leaf: int):
    start = re.match(r'\A(?:import [^\n]+\n)+', raw)
    if not start or raw.count("theorem OMA.solution") != 1:
        raise ValueError("Unexpected accepted proof header")
    body = raw[start.end():].replace("theorem OMA.solution", "theorem solution", 1)
    return start[0]+f"\nnamespace Wider70CachedLeaf{leaf}\n"+body+f"\nend Wider70CachedLeaf{leaf}\n"

def make_plan(bundle, split_leaves=(2,3,4)):
    from zipfile import ZipFile
    with ZipFile(bundle) as z:
        for leaf in (1,2,3,4):
            raw=checked_raw(z.read(f"accepted-proofs/oeis-a194433.R1.H1.R1.H{leaf}.lean"), leaf)
            if leaf in split_leaves:
                steps, exposed=split_legacy(raw,leaf,max_bytes=105000)
                assert not exposed
            else:
                steps=[(f"RoomInput{leaf}",unsplit_legacy(raw,leaf))]
            for name, text in steps:
                yield (leaf,name+".lean",text.encode())
            audit=f"import RoomInput{leaf}\n#print axioms Wider70CachedLeaf{leaf}.solution\n"
            yield (leaf,f"RoomInput{leaf}Audit.lean",audit.encode())

if __name__ == "__main__":
    import argparse, json
    p=argparse.ArgumentParser()
    p.add_argument("bundle",type=Path)
    p.add_argument("--out",type=Path,help="Write replay sources in a fresh directory; omit for a read-only manifest")
    args=p.parse_args()
    if args.out is not None:
        args.out.mkdir(parents=True,exist_ok=False)
    plan=[]
    for leaf,name,contents in make_plan(args.bundle):
        plan.append({"leaf":leaf,"file":name,"bytes":len(contents),"sha256":hashlib.sha256(contents).hexdigest()})
        if args.out is not None:
            (args.out/name).write_bytes(contents)
    print(json.dumps(plan,indent=2,sort_keys=True))
