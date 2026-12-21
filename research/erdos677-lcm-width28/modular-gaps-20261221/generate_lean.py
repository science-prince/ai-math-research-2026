import sys
from math import prod
from verify import rows,bounds
def lit(xs): return '['+','.join(map(str,xs))+']'
def pp(xs): return '['+','.join(f'({a},{b})' for a,b in xs)+']'
lo,hi=map(int,sys.argv[1:]) if len(sys.argv)==3 else (5,28)
print('set_option maxHeartbeats 3000000')
for k,R in rows():
    if not lo<=k<=hi: continue
    print(f'namespace E677Shift.K{k}')
    names=[]
    for i,(q,ds) in enumerate(R):
        B=[prod(range(n+1,n+k+1))%q for n in range(q)]
        allowed=[x for x in range(q) if any(B[(n+d)%q]==x*B[n]%q for d in ds for n in range(q))]
        print(f'def row{i} : Row := ⟨{q},{lit(ds)},{lit(allowed)}⟩')
        print(f'theorem row{i}_sound : row{i}.sound {k} := by\n  unfold Row.sound\n  decide')
        names.append(f'row{i}')
    print(f'def rows : List Row := {lit(names)}')
    print(f'theorem caps_exact : caps {k} = {pp(bounds(k))} := by decide')
    print('set_option maxHeartbeats 15000000 in\nset_option maxRecDepth 100000 in')
    print(f'theorem empty : survivors {k} rows = [] := by decide')
    print(f'theorem noEq (a b n d : Nat) (hp : (a,b) ∈ pool {k})')
    print(f'  (hd : ∀ r, r ∈ rows → d % r.q ∈ r.shifts) : a * block (n+d) {k} ≠ b * block n {k} := by')
    print('  apply fromCertificate (Rs := rows) ?_ empty a b n d hp hd')
    print('  intro r hr')
    print('  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr')
    if len(names)==1: print('  subst r\n  exact row0_sound')
    else:
        print('  rcases hr with '+' | '.join(['rfl']*len(names)))
        for i in range(len(names)): print(f'  · exact row{i}_sound')
    print('#print axioms noEq')
    print(f'end E677Shift.K{k}\n')
