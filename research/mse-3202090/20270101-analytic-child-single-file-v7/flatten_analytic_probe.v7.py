#!/usr/bin/env python3
"""Build a Mathlib-only local probe; this does not alter or replace the official checker."""
from pathlib import Path
from collections import Counter
import re
R=Path('../../deeper-0101-realjoint-v3/work/src')
seen={}; order=[]; outside=set(); stats=Counter()

def strip(s):
    a=[]; n=len(s); i=0; depth=0; literal=False
    while i<n:
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2; a.append(' ')
            else:
                if s[i]=='\n': a.append('\n')
                i+=1
            continue
        if literal:
            a.append(s[i]); i+=1
            if a[-1]=='\\' and i<n:
                a.append(s[i]); i+=1
            elif a[-1]=='"': literal=False
            continue
        if s.startswith('/-',i): depth=1; i+=2; a.append(' '); continue
        if s.startswith('--',i):
            j=s.find('\n',i); i=n if j<0 else j
            continue
        literal=s[i]=='"'; a.append(s[i]); i+=1
    assert depth==0 and not literal
    return ''.join(a)

def dep(mod):
    if mod in seen: return
    f=R/f'{mod}.lean'
    if not f.is_file(): outside.add(mod); return
    txt=strip(f.read_text()); seen[mod]=txt
    for ln in txt.splitlines():
        if ln.startswith('import '):
            for name in ln.split()[1:]: dep(name)
    order.append(mod)

allowed={'maxHeartbeats','maxRecDepth','synthInstance.maxHeartbeats','synthInstance.maxSize'}
decl=re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|nonrec)\s+)*(?:def|abbrev|instance|structure|class|inductive|theorem|lemma|example)\b')
scope=re.compile(r'^(?:namespace\b|(?:noncomputable\s+)?section\b)')
so=re.compile(r'^set_option\s+([\w.]+)\s+(\S+)\s*$')
att=re.compile(r'^attribute\s+\[local instance\]\s+(.*)$')

def flatten(name,txt):
    global stats
    out=[f'\n/- Source module: {name}. -/\nsection']; states=[{}]
    if not imports_mathlib(name) and '[Lean.Grind.Field ' in txt:
        ident=stats['core_numeral_instances']; stats['core_numeral_instances']+=1
        out.append(f'local instance (priority := 2000) cubicBoundOfNat{ident} {{A : Type _}} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k')
    for raw in txt.splitlines():
        ln=raw.strip()
        if not ln:
            if not out or out[-1]!='': out.append('')
            continue
        if ln.startswith('import '): continue
        if ln.startswith(('#print ','#check ')):
            stats['audit_commands_omitted']+=1; continue
        if ln.startswith('set_option linter.'):
            stats['warning_control_omitted']+=1; continue
        if m:=so.fullmatch(ln):
            k,v=m.groups(); assert k in allowed and v.isdigit(),(name,ln)
            states[-1][k]=v; stats['settings_scoped']+=1; continue
        if a:=att.fullmatch(ln):
            for sym in a[1].split():
                n=stats['ordinary_local_instances']; stats['ordinary_local_instances']+=1
                if sym.endswith('Semiring.natCast'):
                    out.append(f'local instance cubicBoundNatCast{n} {{A : Type _}} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast')
                elif sym.endswith('Ring.intCast'):
                    out.append(f'local instance cubicBoundIntCast{n} {{A : Type _}} [h : Lean.Grind.Ring A] : IntCast A := h.intCast')
                else: raise ValueError((name,sym))
            continue
        if scope.match(ln):
            states.append(dict(states[-1])); out.append(raw); continue
        if re.match(r'^end(?:\s|$)',ln):
            if len(states)<=1: raise ValueError(f'Unmatched end in {name}: {ln}')
            states.pop(); out.append(raw); continue
        if decl.match(ln) and states[-1]:
            # Original ambient numeric settings are made local to each proof command.
            for k,v in states[-1].items(): out.append(f'set_option {k} {v} in')
        out.append(raw)
    out += ['end']*len(states)
    return '\n'.join(out)

dep('Cubic590FullAnalytic')
assert len(order)==49 and all(k.startswith(('Mathlib.','Init','Lean.')) for k in outside)
header='\n'.join('import '+x for x in sorted(outside) if x.startswith('Mathlib.'))
# Init-only modules used the Lean.Grind classes by their short names before Mathlib
# was imported. Once in one file, use the exact same classes explicitly.
from functools import cache
@cache
def imports_mathlib(n):
    if n not in seen: return n.startswith('Mathlib.')
    return any(imports_mathlib(a) for l in seen[n].splitlines() if l.startswith('import ') for a in l.split()[1:])
core_names=re.compile(r'(?<![\w.])(CommSemiring|CommRing|Semiring|Ring|Field|OrderedRing)\b')
def original_resolution(n):
    t=seen[n]
    if not imports_mathlib(n):
        if 'open Lean.Grind' in t or 'open Lean Grind' in t:
            t,k=core_names.subn(lambda v:'Lean.Grind.'+v.group(0),t); stats['resolved_original_core_class_names']+=k
            if re.search(r'^open .*\bStd\b', t, re.M):
                t,k=re.subn(r'(?<![\w.])(IsLinearOrder|LawfulOrderLT)\b',r'Std.\1',t)
                stats['resolved_original_core_class_names']+=k
        # Core `0≤island` and `j<i` use ordinary relations. Mathlib adds
        # longer notation tokens `≤i` and `<i`; separate their operands.
        t,k=re.subn(r'([≤≥≠∈∉⊆⊇∣→↔∧∨])(?=[\w(])',r'\1 ',t); stats['core_relation_spaces']+=k
        t,k=re.subn(r'(?<=[\w\)\]])([ \t]*)([<>])(?=[\w(])',lambda v:v.group(1)+v.group(2)+' ',t)
        stats['core_relation_spaces']+=k
    if n in {'CubicVerifiedRoots','CubicVerifiedGammaFromRoots','Cubic645GammaNorm'}:
        t=t.replace('simpa [norm,scalar] using z','simpa [CubicOrderCore.norm,CubicOrderCore.scalar] using z')
        t=t.replace('simp only [norm,scalar]','simp only [CubicOrderCore.norm,CubicOrderCore.scalar]')
    if n=='CubicVerifiedRoots':
        t=t.replace('by simp [List.length_append]; omega','by simp [List.length_append] <;> omega')
        t=t.replace('by rw [body]; exact Nat.le_refl _','by rw [body] <;> exact Nat.le_refl _')
        t=t.replace('  simp [inversions,h,nh] <;> omega','  simp only [inversions, List.filter_cons, h, nh, decide_true, decide_false,\n    Bool.false_eq_true, if_true, if_false, List.length_cons] <;> omega')
    if n in {'Cubic645NormInterface','Cubic590NormWindow'}:
        old = '      simp <;> grind only\n\ndef canonicalPhase'
        new = '      simp at step ⊢ <;> first | omega | linarith only [step]\n\ndef canonicalPhase'
        assert t.count(old)==1,n
        t=t.replace(old,new)
    return t
body='\n'.join(flatten(n,original_resolution(n)) for n in order)
end='''
namespace OMA
/-- Mathematical statement of the analytic step, independent of any unpublished reduction. -/
theorem solution :
    ∀ p q m : ℕ, p.Prime → q.Prime → Odd q → q < p → 14 ≤ m → m % 2 = 0 →
      p ^ 3 = q ^ m + (p - q) → q < 205379000 :=
  Cubic590FullAnalytic.q_upper_even_590
end OMA
'''
text='\n'.join([header,'',body,end]); p=Path('AnalyticBoundMathlibOnlyV7.lean');p.write_text(text)
print(len(text.encode()),'bytes,',len(order),'actual source modules inlined;',dict(stats))
