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
