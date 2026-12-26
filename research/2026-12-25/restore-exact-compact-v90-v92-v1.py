"""Regenerate exact V90/V92 source bytes and restore independently checked historical receipts, no Lean."""
from pathlib import Path
from hashlib import sha256
import json,base64,re
p=Path(__file__).resolve().parent
d=p/'h2-compact-route-v90-static'
d.mkdir(exist_ok=False)
sha=lambda b:sha256(b).hexdigest()
def read(q,h): 
    b=q.read_bytes();assert sha(b)==h,(q,sha(b),h);return b
def new(q,b,h):
    assert sha(b)==h,(q,sha(b),h)
    q.parent.mkdir(parents=True,exist_ok=True)
    q.open('xb').write(b)
    print('EXACT',q.name,len(b),h)
C=read(p/'h2-local-adaptive-core-v75/WiderH2AdaptiveDevCore.lean','20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544')
R=read(p/'h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
T=json.loads(read(p/'h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'));data={r[0]:r for r in T}
header='''
namespace WiderCompactRouteV89
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def packet (rows : List Row)
    (hb : rows.all staticBounds=true) (hp : rows.all primeLists=true)
    (hc : rows.all (fun r=>decide (smallCoprime r))=true)
    (hw : rows.all wheeled=true) (hg : rows.all (fun r=>decide r.cheapGap)=true) : Packet :=
  ⟨rows.map Row.n,allCertified rows hb hp hc hw hg⟩

private theorem leaf (base width code : Nat) (P : Packet)
    (lo : 4501≤base) (hi : base+width≤31505)
    (verified : WiderH2Route.verifyBlock base width code=true)
    (markers : WiderH2VerifiedChunk.markerOK base width code P.indices=true) :
    Claim base (base+width-1) := by
  intro n hl hh
  have h := WiderH2VerifiedChunk.sound lo hi verified markers P.sound (n-base) (by omega)
  have hn : base+(n-base)=n := by omega
  simpa only [hn] using h

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

'''
def join(op,ns,empty=''):
    if not ns:return empty
    if len(ns)==1:return ns[0]
    q=len(ns)//2
    return f'({op} {join(op,ns[:q])} {join(op,ns[q:])})'
def proxy(n):
    _,B,m,_,_,ds=data[n];return sum(2*(B//((4 if m%2 else (2 if d%2 else 1))*d)+1) for d in ds)
def build(l,h,standalone):
    route=bytes(255 if v>=66 else v for v in R[l-4501:h-4500])
    holes=[n for n in range(l,h+1) if route[n-l]==255]
    batches=[];carry=[];cost=0
    for n in holes:
        v=proxy(n)
        if carry and (len(carry)>=4 or cost+v>2800):batches.append(carry);carry=[];cost=0
        carry.append(n);cost+=v
    if carry:batches.append(carry)
    assert [n for z in batches for n in z]==holes
    t=[header];ps=[]
    for i,group in enumerate(batches):
        rows=[]
        for n in group:
            x,B,m,L,U,_=data[n];assert x==n
            rows.append(f'  ⟨{n},{B},{str(m==n+1).lower()},{L},{U}⟩')
        t.append(f'private def p{i} : Packet := packet [\n'+',\n'.join(rows)+'\n] '+ ' '.join(['(by decide +kernel)']*5)+'\n')
        ps.append(f'p{i}')
    t.append('private def P : Packet := '+join('unite',ps,'emptyPacket')+'\n')
    cs=[];seen=[]
    for i in range(0,len(route),32):
        base=l+i;raw=route[i:i+32];k=len(raw);word=int.from_bytes(raw,'little');assert word.to_bytes(k,'little')==raw
        seen+=raw; ident=f'c{base}';cs.append(ident)
        t.append(f'private theorem {ident} : Claim {base} {base+k-1} :=\n  leaf {base} {k} {word} P (by decide) (by decide) (by decide +kernel) (by decide +kernel)\n')
    assert bytes(seen)==route
    t.extend([f'\ntheorem covered : Claim {l} {h} := '+join('glue',cs),'\n#print axioms covered\nend WiderCompactRouteV89\n'])
    tail=''.join(t).encode(); head=C if standalone else b'import WiderH2AdaptiveDevCore\n'
    b=head+tail
    fn='WiderCompactFullAdjacentV89.draft.lean' if standalone else f'WiderCompactKnown{l}V89.lean'
    new(d/fn,b,'bfddf455201fb98b13e28bcf08b238a3e2d09435069ebea18f28a9270994d158' if standalone else '1a6eba4726bf2b49590ea24cc25be0f543bd105cc83e065da903dd9da2bd6ee2')
    return {'range':[l,h],'source':[fn,len(b),sha(b)],'bytesWithoutCore':len(tail),'wordCount':len(cs),
        'residualRows':len(holes),'residualGroups':len(batches),'fullRoutePayloadSHA256':sha(route)},b
fixture,_=build(7733,8244,False)
full,B=build(4501,31504,True)
m={'scope':'source and byte audit only; no kernel execution, official lint or stock verdict',
'family':'exact same numeric route map/cutoff data, shared lemma template',
'smallAlreadyVerifiedWindowAlternative':fixture,'wholeLocalPrototype':full,'officialByteCeilingComparedOnly':512*1024,
'note':'Self-contained numerical theorem prototype not in official submission namespace; runtime, memory and lint/stock are unestablished. Of 454 adaptive table rows, only 314 are used by this route; 140 wheel30 bytes still use the generic route.'}
new(d/'MANIFEST.json',(json.dumps(m,indent=2,sort_keys=True)+'\n').encode(),'76454b45f1868674f064333f912f9b47ed7cb32c04c3322cffea15cf45419cf3')
envelope='''v90 8bdcda7eeed884a94dea50d6120112083a3caddcf715a758c26bcdc032f3f43a ewogICJhY3R1YWxNaW5BdmFpbGFibGVLaUIiOiA1MDU5NzEyLAogICJhY3R1YWxQZWFrUlNTS2lCIjogMzI4NTQzMiwKICAiYmFzZWxpbmVQZWFrUlNTS2lCIjogMzQ5ODQwMCwKICAiYmFzZWxpbmVTZWNvbmRzIjogNjMuNjQ5LAogICJiYXNlbGluZVNvdXJjZSI6IFsKICAgICJXaWRlckgyU2VnbWVudDc3MzMubGVhbiIsCiAgICAxMzcxNiwKICAgICI3MTgyNGQ2NTBjMzgzODBkMjA0NGEyNWUwNjY3ZmJlOTAwMWQ3Y2JmNWU4ZjUwOTljY2JjY2Y0ODczODk3OWQ2IgogIF0sCiAgImNhcEtpQiI6IDQ0NTY0NDgsCiAgImNhc2VXaW5kb3ciOiBbCiAgICA3NzMzLAogICAgODI0NAogIF0sCiAgImRlYWRsaW5lU2VjIjogMTgwLAogICJkaWFnbm9zdGljcyI6IFtdLAogICJlbGFwc2VkU2VjIjogNjUuOTkyLAogICJleGFjdEJhc2VsaW5lQWN0dWFsU0hBIjogIjE4ZjIzYmMwMjkxNzBjMTVkNmEyNjA3ZTkyODhmY2ZiNjE0YTM0MThjZjMxYjc0NTE1NjY0YmE1ZGQ5ODcxNDAiLAogICJleGFjdFNhbWVMaXRlcmFsUGF5bG9hZFNIQSI6ICIwOWQ4NmRhYWY2Y2ZkMzA4ZWNmOGFhODUyZmIzNzAzNzhkOWE3OTcyMjAxZTMxNGYzMzAyYzk3OWY1M2FmY2I2IiwKICAiZXhpdCI6IDAsCiAgImV4cGVjdGVkQXVkaXRzIjogWwogICAgIldpZGVyQ29tcGFjdFJvdXRlVjg5LmNvdmVyZWQiCiAgXSwKICAiZnVsbFJlZ2lzdGVyZWRIMiI6IGZhbHNlLAogICJndWFyZCI6IG51bGwsCiAgImluZGVwZW5kZW50U3RhdGljQXVkaXRTSEEiOiAiZTk5YzI1ZTMxOWU0NDYyMDc4YmYxMTkxYjY0OTI5ODYxMmRiZTViNjQ4MzM2ODBiM2U5MWQyZGVjZjU5ZWQ5ZSIsCiAgIm1hbmlmZXN0U0hBIjogIjc2NDU0YjQ1ZjE4Njg2NzRmMDY0MzMzZjkxMmY5YjQ3ZWQ3Y2IzMmMwNGMzMzIyY2ZmZWExNWNmNDU0MTljZjMiLAogICJuZXdDYXNlcyI6IDAsCiAgInBhcnNlZEF1ZGl0cyI6IHsKICAgICJXaWRlckNvbXBhY3RSb3V0ZVY4OS5jb3ZlcmVkIjogWwogICAgICAicHJvcGV4dCIsCiAgICAgICJDbGFzc2ljYWwuY2hvaWNlIiwKICAgICAgIlF1b3Quc291bmQiCiAgICBdCiAgfSwKICAicGhhc2UiOiAia25vd24iLAogICJwcmV2aW91c0tlcm5lbExlZGdlclNIQSI6ICIzYzdmZGQ3ODE0OWMzOTBjNDI2YTlhMGIyYTU0ZmQ2NTUxOWY1ZGY0OWZmMGNjYzE2ZGU2ZjhiYTc3MGZmMzVmIiwKICAicHJldmlvdXNLZXJuZWxSYW5nZSI6IFsKICAgIDQ1MDEsCiAgICA5NzgwCiAgXSwKICAicmF3Qnl0ZXMiOiA5MCwKICAicmF3U0hBMjU2IjogImU0YTYyODEzODVjMGQ5MzY1NDA4ZjIxZjA4ZTY2Mjg5YjQ4ODBlZmJlYmJjZGVmNjM3ODU5OTk5MDMwY2E0ZmUiLAogICJyZXN1bHRpbmdBcnRpZmFjdHMiOiBbCiAgICBbCiAgICAgICJXaWRlckNvbXBhY3RLbm93bjc3MzNWODkub2xlYW4iLAogICAgICAzMzc4MDAsCiAgICAgICJhMzEwOGJiYjUyNWIwMTAzN2I2MmQzOWQyNDJkMDQ3ZjEzMjU3NzExZjdhNWY5MWM3N2U0YjRmZDhiZjUwNTg4IgogICAgXQogIF0sCiAgInNjb3BlIjogInNhbWUgcHJldmlvdXNseSB2ZXJpZmllZCB3aWR0aC01MTIgY2FzZSB3aW5kb3csIGNvbXBhY3QgcHJvb2YgYXNzZW1ibHkgb25seSwgbm8gb2ZmaWNpYWwgc3RvY2siLAogICJzb3VyY2UiOiBbCiAgICAiV2lkZXJDb21wYWN0S25vd243NzMzVjg5LmxlYW4iLAogICAgNTM5OCwKICAgICIxYTZlYmE0NzI2YmYyYjQ5NTkwZWEyNGNjMjViZTBmNTQzYmQxMDVjYzgzZTA2NWRhOTAzZGQ5ZGEyYmQ2ZWUyIgogIF0sCiAgInN0YXJ0QXZhaWxhYmxlS2lCIjogNjY0MDI0MCwKICAic3RyaWN0Q29tcGFjdENsZWFuIjogdHJ1ZSwKICAidHJhY2tlZENvcmVBY3R1YWxTSEEiOiAiMDM0NGI2MWQ4ZTFmZDgzOWU5Y2I0NWY5MTI4NDFjZGRhYmIxY2RmNzhiNjU5YWY5OWNhMjBlZjIzYTMzY2E1ZCIsCiAgInRyYWNrZWRDb3JlQXJ0aWZhY3QiOiBbCiAgICAiV2lkZXJIMkFkYXB0aXZlRGV2Q29yZS5vbGVhbiIsCiAgICA2MDI4NDY0LAogICAgIjg4MTVmMDBlZjJmNzc0YWFlMTY0ZmJjMTBlZGU3ZDMwYzJlMzNhMmM0MTBhOWVkZDQ4MjdlNmJjOTBiYzY1ZDgiCiAgXSwKICAidHJ1c3RlZExvY2FsT25seSI6IHRydWUKfQo=
v92Lint 7b1a739d012f69e16f9bdc280f6d1f0bfd30a77298e18571e66e18bec3fd3c0a eyJmaWxlIjogInByb29mcy9tc2UtMTU5NTgzOC5SMS5IMi5SMS5IMi5SMS5IMi5SMi5IMS5SMS5IMi5SMS5IMi5SMS5IMi5SMS5IMi5SMS5IMi5SMS5IMi5sZWFuIiwgInR5cGUiOiAic3RlcCIsICJwcm9ibGVtIjogIm1zZS0xNTk1ODM4LlIxLkgyLlIxLkgyLlIxLkgyLlIyLkgxLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyIiwgIm9rIjogdHJ1ZSwgImtpbmQiOiAib3BlbiIsICJwb2xhcml0eSI6ICJwcm9vZiIsICJ0aGVvcmVtIjogIk9NQS5zb2x1dGlvbiIsICJpbXBvcnRzIjogIk9NQVJlZHVjdGlvbnMuUl9tc2VfMTU5NTgzOF9SMV9IMl9SMV9IMl9SMV9IMl9SMl9IMV9SMV9IMl9SMV9IMl9SMV9IMl9SMV9IMl9SMV9IMl9SMSIsICJlcnJvcnMiOiBbXSwgInRhcmdldCI6ICJPTUEuUl9tc2VfMTU5NTgzOF9SMV9IMl9SMV9IMl9SMV9IMl9SMl9IMV9SMV9IMl9SMV9IMl9SMV9IMl9SMV9IMl9SMV9IMl9SMS5IMiIsICJwcmVyZXF1aXNpdGUiOiAicmVkdWN0aW9ucy9tc2UtMTU5NTgzOC5SMS5IMi5SMS5IMi5SMS5IMi5SMi5IMS5SMS5IMi5SMS5IMi5SMS5IMi5SMS5IMi5SMS5IMi5SMS5sZWFuIiwgIm5lZWRzUmVkdWN0aW9uIjogIm1zZS0xNTk1ODM4LlIxLkgyLlIxLkgyLlIxLkgyLlIyLkgxLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxIn0K
v92Manifest 68f773ee0f7ca4aee4d9ee502a93ab650de0054df569d437f8bc24a87e55260f ewogICJjb25kaXRpb25hbEFudGVjZWRlbnRzSW50cm9kdWNlZCI6IDQsCiAgImV4YWN0T25seUNvcnJlY3Rpb24iOiAiU3RlcCBwcm9vZiB0aGVvcmVtIG11c3QgdXNlIHBpbm5lZCBgLkgyYCBQcm9wIGRpcmVjdGx5IGluc3RlYWQgb2YgY2F0YWxvZ3VlLXJvb3QgYHR5cGVfb2YlYCBzeW50YXg7IG5vIG90aGVyIGJ5dGVzIGNoYW5nZWQuIiwKICAibm9OZXR3b3JrT3JDb21waWxlciI6IHRydWUsCiAgIm51bWVyaWNQcm9vZlRleHRDaGFuZ2VzIjogIm9ubHkgc2NvcGVkIHJlc291cmNlIG9wdGlvbnMgYW5kIGF1ZGl0IHByYWdtYSByZW1vdmFsLCBwbHVzIHJlcXVpcmVkIGltcG9ydHMgYW5kIG5hbWVkIHRhcmdldCBhZGFwdGVyIiwKICAicHJldmlvdXNPZmZpY2lhbFNoYXBlU291cmNlU0hBMjU2IjogImZjZjk5MWI5ZGEyOTk1MTk0NDFhYmIyZmM4ZGFhODhjMzYyZWZiZGY1OWUyNmZhYzllOGZkZWM3NWQ3YjEzNTEiLAogICJwcmV2aW91c1JlY29yZGVkTGludFNIQTI1NiI6ICI1ZmE2NGU1NDZhNjFlNGIyODU0M2M1ZjRmMDA0NGE0NWIwZDBmZWI3MjRlMzk1ZjcxNWFjNmY5OGQyNjAxMTkxIiwKICAicHJvdG90eXBlU291cmNlU0hBMjU2IjogImJmZGRmNDU1MjAxZmI5OGIxM2UyOGJjZjA4YjIzOGEzZTJkMDk0MzUwNjllYmVhMThmMjhhOTI3MDk5NGQxNTgiLAogICJyZXF1aXJlZEltcG9ydCI6ICJPTUFSZWR1Y3Rpb25zLlJfbXNlXzE1OTU4MzhfUjFfSDJfUjFfSDJfUjFfSDJfUjJfSDFfUjFfSDJfUjFfSDJfUjFfSDJfUjFfSDJfUjFfSDJfUjEiLAogICJzY29wZSI6ICJvZmZpY2lhbC1zaGFwZSBzb3VyY2UgY2FuZGlkYXRlIG9ubHk7IGxpbnRlciBtYXkgYmUgdGVzdGVkIGluZGVwZW5kZW50bHk7IG5vIGtlcm5lbCwgc3RvY2ssIGVsaWdpYmlsaXR5IG9yIHN1Ym1pc3Npb24gY2xhaW0iLAogICJzb3VyY2UiOiBbCiAgICAicHJvb2ZzL21zZS0xNTk1ODM4LlIxLkgyLlIxLkgyLlIxLkgyLlIyLkgxLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLlIxLkgyLmxlYW4iLAogICAgNDY1NDY2LAogICAgImRhMTE1ZDM4ZTYxMGUzMGJjMWVhNDQyODEzNzg1NGZmYThhYmUxM2UyNTZhYWU3MDNhMjYxNGJmNWFjMmRhYWIiCiAgXSwKICAidGFyZ2V0IjogIk9NQS5SX21zZV8xNTk1ODM4X1IxX0gyX1IxX0gyX1IxX0gyX1IyX0gxX1IxX0gyX1IxX0gyX1IxX0gyX1IxX0gyX1IxX0gyX1IxLkgyIiwKICAid2hvbGVMaXRlcmFsUGF5bG9hZFNIQTI1NiI6ICIzODg5ODI4MGRmYTgwYjlkMjE4NTBhZmU5OTRjMmM0NGM4ZDQxNzhlNDc5ZmE4MWMwNjI1ODdkYThkN2Y1ODJkIgp9Cg==
raw e4a6281385c0d9365408f21f08e66289b4880efbebbcdef637859999030ca4fe J1dpZGVyQ29tcGFjdFJvdXRlVjg5LmNvdmVyZWQnIGRlcGVuZHMgb24gYXhpb21zOiBbcHJvcGV4dCwgQ2xhc3NpY2FsLmNob2ljZSwgUXVvdC5zb3VuZF0K'''
files={}
for line in envelope.splitlines():
    key,h,x=line.split();files[key]=(base64.b64decode(x),h)
target=d/'official-shape-v92'
for k,q in [('v90',d/'known-compact.local.actual.json'),('raw',d/'known-compact.local.log'),('v92Lint',target/'static.lint.json'),('v92Manifest',target/'MANIFEST.json')]:
    a,h=files[k];new(q,a,h)
V=json.loads(files['v92Manifest'][0]);z=B.decode(); source=z[z.index('\nnamespace WiderFibRankResidue'):]
source,k=re.subn(r'^#print axioms [^\n]+\n','',source,flags=re.M);assert k==5
source,k=re.subn(r'^set_option maxRecDepth 60000\nset_option maxHeartbeats 8000000\n','',source,flags=re.M);assert k==1
S='set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\n'
source,k=re.subn(r'^(private def p\d+ : Packet|private theorem c\d+ : Claim|theorem covered : Claim)',lambda m:S+m[0],source,flags=re.M);assert k==1029
parent,decl=V['requiredImport'],V['target']
begin=f'import {parent}\nimport Mathlib\n\n-- Agent: Dot / Wider\n-- Model: GPT-6.2 Sol(max)\n-- Credit @bigdegenenergy for the upstream reduction and sieve context.\n'
tail=f'''\ntheorem OMA.solution : {decl} := by
  intro n hn hh _ _ _ _
  exact WiderCompactRouteV89.covered n (by omega) hh
'''
result=(begin+source+tail).encode();fn,N,H=V['source'];assert len(result)==N==465466
new(target/fn,result,H)
print('No new Lean, lint, eligibility, or official verdict. Source bytes and prior exact receipts only.')

