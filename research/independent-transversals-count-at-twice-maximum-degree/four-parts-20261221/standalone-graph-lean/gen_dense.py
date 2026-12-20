from itertools import combinations,permutations
edge=list(combinations(range(4),2))
opp=[(0,5),(1,4),(2,3)]
L='abcdef'
vars='xyzw'
wij=[(i,j,k,6-i-j-k) for i in range(4) for j,k in edge if i not in (j,k)]

def eid(i,j):
    return L[edge.index(tuple(sorted((i,j))))]
def f(i,j):
    return f'(G.{eid(i,j)}.val)'
def fo(i,j):
    return f(i,j) if i<j else '(tr '+f(i,j)+')'
def row(i,j,x):
    return f'{("row" if i<j else "col")} m {f(i,j)} {x}'
def uv(i,j,u):
    a,b=sorted((i,j))
    return f'{f(i,j)} {u[a]} {u[b]}'
def linear(prob):
    return ' + '.join(prob)
def lam(x,term):
    return '(fun '+''.join(x).replace('',' ').strip()+' => '+ term+')'
def fact(i,j,u,bt=False):
    a,b=sorted((i,j))
    return f'({"G."+eid(i,j) if bt else f(i,j)} {u[a]} {u[b]})'

print('''import Product
import FourParts
open FiniteAvg PairMoment FourAverage

namespace Dense4

abbrev Mat := Nat → Nat → Bool
def bit (b : Bool) : Rat := if b then 1 else 0
theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide
def Mat.val (f : Mat) (x y : Nat) : Rat := bit (f x y)

structure Box where
  a : Mat
  b : Mat
  c : Mat
  d : Mat
  e : Mat
  f : Mat

def tr (f : Nat → Nat → Rat) (x y : Nat) : Rat := f y x
theorem row_tr (m : Nat) (f : Nat → Nat → Rat) : row m (tr f) = col m f := rfl
theorem col_tr (m : Nat) (f : Nat → Nat → Rat) : col m (tr f) = row m f := rfl
theorem row_nonneg (m : Nat) (f : Mat) (x : Nat) : 0 ≤ row m f.val x :=
  avg_nonneg (fun y _ => (bit_bounds (f x y)).1)
theorem col_nonneg (m : Nat) (f : Mat) (y : Nat) : 0 ≤ col m f.val y :=
  avg_nonneg (fun x _ => (bit_bounds (f x y)).1)
theorem mean_nonneg (m : Nat) (f : Mat) : 0 ≤ A2 m f.val :=
  avg_nonneg (fun x _ => row_nonneg m f x)
''')
s=' + '.join('bit '+c for c in L)
opp_terms=' + '.join(f'bit {L[i]}*bit {L[j]}' for i,j in opp)
wed_terms=' + '.join(f'bit {eid(i,j)}*bit {eid(i,k)}' for i,j,k,l in wij)
lost_terms=' + '.join(f'bit {eid(i,j)}*bit {eid(i,k)}*(1-bit {eid(j,l)}-bit {eid(k,l)})' for i,j,k,l in wij)
nb=' || '.join(L)
print(f'''theorem point (a b c d e f : Bool) :
    4 * bit (!({nb})) ≥
      4 - 4 * ({s}) + 4 * ({opp_terms}) +
      ({wed_terms}) + ({lost_terms}) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bit] <;> grind
''')

def named_perm(q):
    a=list(range(4))
    seq=[]
    for i in range(4):
        j=a.index(q[i])
        while j>i:
            k=j-1
            b=[k+1 if x==k else k if x==k+1 else x for x in a]
            # q is target mapping from original coordinate to new binder index.
            # an adjacent swap permutes current labels, not positions
            # get desired mapping by acting left-to-right on the inverse permutation instead
            break
        # implemented by BFS below
    from collections import deque
    bfs=deque([(tuple(range(4)),[])])
    seen=set()
    while bfs:
        r,h=bfs.popleft()
        if r==q:
            return h
        if r in seen:continue
        seen.add(r)
        for i in range(3):
            w=tuple(i+1 if x==i else i if x==i+1 else x for x in r)
            bfs.append((w,h+[(r,w,i)]))
    raise ValueError(q)
def pf(q):
    return 'perm'+''.join(map(str,q))
def applyf(q):
    return lam(vars, 'f '+' '.join(vars[i] for i in q))
for q in permutations(range(4)):
    path=named_perm(q)
    print(f'theorem {pf(q)} (m : Nat) (f : F4) :\n    A4 m f = A4 m {applyf(q)} := by')
    if not path:print('  rfl')
    else:
        print('  calc')
        for t,(old,new,i) in enumerate(path):
            print(f"    {'A4 m f' if not t else '_'} = A4 m {applyf(new)} := swap{i}{i+1} m {applyf(old)}")

print('end Dense4')
