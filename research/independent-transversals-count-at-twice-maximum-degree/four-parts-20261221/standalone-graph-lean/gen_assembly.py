from itertools import combinations
edges=list(combinations(range(4),2)); letters='abcdef'; X='xyzw'
opp=[(0,5),(1,4),(2,3)]
wedges=[(i,j,k,6-i-j-k) for i in range(4) for j,k in edges if i not in [j,k]]
def l(i,j):return letters[edges.index(tuple(sorted((i,j))))]
def M(i,j):return f'G.{l(i,j)}.val'
def O(i,j):return M(i,j) if i<j else f'(tr {M(i,j)})'
def q(i,j,z):return f'{"row" if i<j else "col"} m {M(i,j)} {z}'
def qm(i,j):return f'{"row" if i<j else "col"} m {M(i,j)}'
def val(i,j,cs=X,isbool=False):
 a,b=sorted((i,j))
 return f'({"G."+l(i,j) if isbool else M(i,j)} {cs[a]} {cs[b]})'
def fun(cs,obj):return f'(fun {" ".join(cs)} => {obj})'
def suma(t):return ' + '.join(t)
def perm(i,j,k,h):
 a=(i,j,k,h)
 return 'perm'+''.join(str(a.index(x)) for x in range(4))
def Wdef(i,j,k):return f'(A m (fun x => {q(i,j,"x")} * {q(i,k,"x")}))'
def Rdef(i,j,k):
 if i<j:
    return f'(A2 m (fun x y => {M(i,j)} x y * {q(i,k,"x")} * {q(j,i,"y")}))'
 return f'(A2 m (fun x y => {M(i,j)} x y * {q(i,k,"y")} * {q(j,i,"x")}))'
def Ldef(i,j,k,h):
 return fun(X,f'{val(i,j)}*{val(i,k)}*(1-{val(j,h)}-{val(k,h)})')
def Wname(i,j,k):
 return f'w{i}{min(j,k)}{max(j,k)}'
def Rname(i,j,k):
 return f'r{i}{j}{k}'
def Lname(i,j,k):
 return f'l{i}{j}{k}'
def Wcall(i,j,k):
 return Wname(i,j,k)+' m G'
def Rcall(i,j,k):
 return Rname(i,j,k)+' m G'
def Lcall(i,j,k):
 return Lname(i,j,k)+' m G'
def prow(i):
 return [q(i,j,'x') for j in range(4) if i!=j]
def mean(i,j):return f'A2 m {M(i,j)}'
def avgW(i,j,k):return f'(A4 m {fun(X,val(i,j)+"*"+val(i,k))})'
args='(m : Nat) (hm : 0 < m) (G : Box)'

print('''import Dense4
open FiniteAvg PairMoment FourAverage Dense4

namespace FourAssembly
set_option linter.unusedVariables false

theorem vertexMoment {m : Nat} (hm : 0 < m) (f g h : Nat → Rat) :
    (A m f + A m g + A m h)*(A m f + A m g + A m h) ≤
     A m (fun x => f x*f x) + A m (fun x => g x*g x) + A m (fun x => h x*h x)
        + 2*(A m (fun x => f x*g x)+A m (fun x => f x*h x)+A m (fun x => g x*h x)) := by
  have H := variance hm (fun x => f x + g x + h x)
  simp only [avg_add] at H
  have eq : A m (fun x => (f x+g x+h x)*(f x+g x+h x)) =
     A m (fun x => f x*f x + g x*g x + h x*h x +
          2*(f x*g x+f x*h x+g x*h x)) := by
    apply avg_congr
    intro i hi
    grind
  rw [eq] at H
  simp only [avg_add, avg_scale] at H
  exact H

theorem pair_split {m : Nat} (f : Nat → Nat → Rat)
    (u₁ u₂ v₁ v₂ : Nat → Rat)
    (hb : ∀ x < m, ∀ y < m, 0 ≤ f x y ∧ f x y ≤ 1)
    (hr : ∀ x < m, row m f x + (u₁ x + u₂ x) ≤ 1/2)
    (hs : ∀ y < m, col m f y + (v₁ y + v₂ y) ≤ 1/2)
    (hu : ∀ x < m, 0 ≤ u₁ x + u₂ x) (hv : ∀ y < m, 0 ≤ v₁ y + v₂ y) :
   (A m (fun x => row m f x * u₁ x) + A m (fun x => row m f x * u₂ x)
      + A m (fun y => col m f y * v₁ y) + A m (fun y => col m f y * v₂ y))/2
   - A2 m (fun x y => f x y * u₁ x * col m f y)
   - A2 m (fun x y => f x y * u₂ x * col m f y)
   - A2 m (fun x y => f x y * v₁ y * row m f x)
   - A2 m (fun x y => f x y * v₂ y * row m f x) ≤ E m f := by
   have K := pair_defect m f (fun x => u₁ x+u₂ x) (fun y => v₁ y+v₂ y) hb hr hs hu hv
   rw [pair_rearrange] at K
   simp only [Rat.mul_add, Rat.add_mul, avg_add, pair_add] at K
   grind
''')
for i in range(4):
 print(f'def cap{i} (m : Nat) (G : Box) : Prop := ∀ x < m, {suma(prow(i))} ≤ 1/2')
 print(f'theorem meanCap{i} {args} (h : cap{i} m G) : {suma(mean(i,j) for j in range(4) if j!=i)} ≤ 1/2 := by')
 print(f'  have H : A m {fun("x",suma(prow(i)))} ≤ A m (fun _ => 1/2) := avg_mono h')
 print('  simpa only [avg_add, row_mean, col_mean, avg_const hm] using H')
for i,j in edges:
 L=l(i,j)
 others=[k for k in range(4) if k not in [i,j]]
 print(f'theorem p{L} {args} : A4 m {fun(X,val(i,j))} = {mean(i,j)} := by')
 print(f'  rw [{perm(i,j,*others)}]')
 print('  exact four_pair hm _')
for idx,(c,d) in enumerate(opp):
 i,j=edges[c]; k,h=edges[d]
 print(f'theorem opp{idx} (m : Nat) (G : Box) : A4 m {fun(X,val(i,j)+"*"+val(k,h))} = ({mean(i,j)})*({mean(k,h)}) := by')
 print(f'  rw [{perm(i,j,k,h)}]')
 print('  exact four_disjoint m _ _')
for i,j,k,h in wedges:
 print(f'def {Wname(i,j,k)} (m : Nat) (G : Box) : Rat := {Wdef(i,j,k)}')
 for j0,k0 in [(j,k),(k,j)]:
    print(f'def {Rname(i,j0,k0)} (m : Nat) (G : Box) : Rat := {Rdef(i,j0,k0)}')
 print(f'def {Lname(i,j,k)} (m : Nat) (G : Box) : Rat := A4 m {Ldef(i,j,k,h)}')
 print(f'theorem mean{Wname(i,j,k)} {args} : {avgW(i,j,k)} = {Wcall(i,j,k)} := by')
 print(f'  rw [{perm(i,j,k,h)}]')
 print(f'  exact four_wedge hm {O(i,j)} {O(i,k)}')
 print(f'theorem lower{Lname(i,j,k)} {args} (hj : cap{j} m G) (hk : cap{k} m G) :')
 print(f'    {Rcall(i,j,k)} + {Rcall(i,k,j)} ≤ {Lcall(i,j,k)} := by')
 for leaf,nm in [(j,'uj'),(k,'uk')]:
    other=k if leaf==j else j
    print(f'  have {nm} : ∀ x < m, {q(leaf,i,"x")} + {q(leaf,h,"x")} ≤ 1/2 := by')
    print(f'    intro x hx; have H := h{"j" if leaf==j else "k"} x hx')
    print(f'    have J := {"row" if leaf<other else "col"}_nonneg m G.{l(leaf,other)} x')
    print('    grind')
 print(f'  have H := wedge_reserve hm {O(i,j)} {O(i,k)} {O(j,h)} {O(k,h)}')
 print(f'    (fun x _ y _ => (bit_bounds (G.{l(i,j)} {"x y" if i<j else "y x"})).1)')
 print(f'    (fun x _ y _ => (bit_bounds (G.{l(i,k)} {"x y" if i<k else "y x"})).1) uj uk')
 for leaf,other,nm in [(j,k,'eqj'),(k,j,'eqk')]:
    raw=f'A2 m (fun x y => {O(i,leaf)} x y * row m {O(i,other)} x * col m {O(i,leaf)} y)'
    print(f'  have {nm} : {raw} = {Rcall(i,leaf,other)} := by')
    if i>leaf:
        print(f'    rw [pair_swap m {raw[len("A2 m "):]}]')
    print('    rfl')
 print('  rw [eqj, eqk] at H')
 print(f'  unfold {Lname(i,j,k)}')
 print(f'  rw [{perm(i,j,k,h)}]')
 print('  exact H')

# Only these names expose the entire numerical theorem to clients.
groups=[(i,j,k) for i,j,k,h in wedges]
bs=' || '.join(val(i,j,isbool=True) for i,j in edges)
print(f'def probability (m : Nat) (G : Box) : Rat := A4 m {fun(X,"bit !("+bs+")")}')
print(f'def T (m : Nat) (G : Box) : Rat := {suma(mean(i,j) for i,j in edges)}')
print(f'def D (m : Nat) (G : Box) : Rat := {suma("("+mean(*edges[j])+")*("+mean(*edges[k])+")" for j,k in opp)}')
print(f'def W (m : Nat) (G : Box) : Rat := {suma(Wcall(*g) for g in groups)}')
print(f'def R (m : Nat) (G : Box) : Rat := {suma("("+Rcall(i,j,k)+" + "+Rcall(i,k,j)+")" for i,j,k in groups)}')
print(f'def LL (m : Nat) (G : Box) : Rat := {suma(Lcall(*g) for g in groups)}')
print(f'def E0 (m : Nat) (G : Box) : Rat := {suma("E m "+M(i,j) for i,j in edges)}')
print(f'''theorem graph_point {args} : 4 - 4*T m G + 4*D m G + W m G + LL m G ≤
    4*probability m G := by
  have H := four_mono (m := m) (fun x _ y _ z _ w _ =>
    point {' '.join(val(i,j,isbool=True) for i,j in edges)})
  simp only [four_add, four_sub, four_scale, four_const hm] at H
  change 4 - 4*({suma('A4 m '+fun(X,val(i,j)) for i,j in edges)})
    + 4*({suma('A4 m '+fun(X,val(*edges[j])+'*'+val(*edges[k])) for j,k in opp)})
    + ({suma(avgW(*g) for g in groups)}) + LL m G ≤ 4*probability m G at H
  rw [{', '.join('p'+l(i,j)+' m hm G' for i,j in edges)}] at H
  rw [opp0 m G, opp1 m G, opp2 m G] at H
  rw [{', '.join('mean'+Wname(*g)+' m hm G' for g in groups)}] at H
  exact H
''')
caps=' '.join(f'(h{i} : cap{i} m G)' for i in range(4))
print(f'''theorem sum_R {args} {caps} : R m G ≤ LL m G := by
  unfold R LL''')
for i,j,k,h in wedges:
 print(f'  have H{i}{j}{k} := lower{Lname(i,j,k)} m hm G h{j} h{k}')
print('  grind')
print('''theorem avg_mul_comm (m : Nat) (f g : Nat → Rat) :
    A m (fun x => f x*g x) = A m (fun x => g x*f x) := by
  apply avg_congr
  intro x hx
  exact Rat.mul_comm _ _
''')
for i,j in edges:
 other=[k for k in range(4) if k not in [i,j]]
 funs=[qm(i,k) for k in other]+[qm(j,k) for k in other]
 Ws=[Wcall(i,j,k) for k in other]+[Wcall(j,i,k) for k in other]
 Rs=[Rcall(i,j,k) for k in other]+[Rcall(j,i,k) for k in other]
 print(f'''theorem split{l(i,j)} (m : Nat) (G : Box) (hi : cap{i} m G) (hj : cap{j} m G) :
    ({suma(Ws)})/2 {' '.join("- "+r for r in Rs)} ≤ E m {M(i,j)} := by''')
 print(f'''  have K := pair_split (m := m) {M(i,j)} ({funs[0]}) ({funs[1]}) ({funs[2]}) ({funs[3]})
    (fun x _ y _ => bit_bounds (G.{l(i,j)} x y))
    (fun x hx => by have H := hi x hx; grind)
    (fun x hx => by have H := hj x hx; grind)
    (fun x hx => by have J := {"row" if i<other[0] else "col"}_nonneg m G.{l(i,other[0])} x;
                    have K := {"row" if i<other[1] else "col"}_nonneg m G.{l(i,other[1])} x; grind)
    (fun x hx => by have J := {"row" if j<other[0] else "col"}_nonneg m G.{l(j,other[0])} x;
                    have K := {"row" if j<other[1] else "col"}_nonneg m G.{l(j,other[1])} x; grind)''')
 print(f'  unfold {" ".join(Wname(i,j,k) for k in other)} {" ".join(Wname(j,i,k) for k in other)}')
 if any(j>k for k in other) or any(i>k for k in other):
    for a,b in [(i,j),(j,i)]:
      for k in other:
       if b>k:
        print(f'  rw [avg_mul_comm m ({qm(a,k)}) ({qm(a,b)})]')
 print('  exact K')
print(f'''theorem E_lower (m : Nat) (G : Box) {caps} : W m G - R m G ≤ E0 m G := by
  unfold W R E0''')
for i,j in edges:
 print(f'  have q{l(i,j)} := split{l(i,j)} m G h{i} h{j}')
print('  grind')
print(f'''theorem moment_lower {args} :''')
print(f'    {" + ".join(f"({suma(mean(i,j) for j in range(4) if j!=i)})*({suma(mean(i,j) for j in range(4) if j!=i)})" for i in range(4))} ≤')
print('    2*W m G + T m G/2 + 2*(' + suma(f'({mean(i,j)})*({mean(i,j)})' for i,j in edges) + ') - E0 m G := by')
for i in range(4):
 print(f'  have U{i} := vertexMoment hm '+ ' '.join(f'({qm(i,j)})' for j in range(4) if i!=j))
 print(f'  simp only [row_mean,col_mean] at U{i}')
print('  unfold W T E0 E ' + ' '.join(Wname(*g) for g in groups))
print('  grind')
print(f'''theorem four_probability {args} {caps} : (1 : Rat)/8 ≤ probability m G := by
  apply FourParts.assemble {' '.join(f'({mean(i,j)})' for i,j in edges)} (W m G) (E0 m G) (probability m G)
  · have K : {' ∧ '.join('0 ≤ '+mean(i,j) for i,j in edges)} := ⟨{', '.join('mean_nonneg m G.'+l(i,j) for i,j in edges)}⟩
    grind
  · exact meanCap0 m hm G h0
  · exact meanCap1 m hm G h1
  · exact meanCap2 m hm G h2
  · exact meanCap3 m hm G h3
  · exact moment_lower m hm G
  · have H := graph_point m hm G
    have J := sum_R m hm G h0 h1 h2 h3
    have K := E_lower m G h0 h1 h2 h3
    unfold T D at H
    grind
#print axioms FourAssembly.four_probability
end FourAssembly''')
