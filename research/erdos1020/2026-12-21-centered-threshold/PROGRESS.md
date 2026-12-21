# Exact all-rank cutoff of the Erdős 1020 bucket recurrence
Stage for the hypergraph matching H2 strip, not a full H2 proof. We analyze the existing bucket recurrence used in personal PR #284 (the earlier bucket implication is already established, not credited here). Let s=k−1>=40, L=r−1>=2. Define
```
R_L(y) = product_{j=0}^{s−1} (y−j)/(y−L−j),   y>s+L−1
rho_L = ((2s+1)L+s)/(L(s+1)).
```
R_L decreases continuously from infinity to 1, so R_L(y)=rho_L has a unique root b_L and B_L=ceil(b_L) is the least passing integer. The archived threshold recurrence is T_2=floor((5s+4)/2), T_(L+1)=s+1+max(T_L,L(s+1),B_L). We prove T_(L+1)=s+1+B_L exactly for all s>=40,L>=2. Exactness is only for this numerical method, not an optimal threshold for the hypergraph problem.

## Remove inherited-rank dependence
Use also R_L(y)=product_{j=0}^{L−1}(y−j)/(y−s−j). At T_2, R_2>=((5s+4)/(3s+4))²>5/2>rho_2 (cross the denominator; 5s²−40s−48>0). Hence B_2>T_2>=2(s+1). At y=14s/5, R_2<=((14s−5)/(9s−5))²<101/41<=rho_2, so B_2<=ceil(14s/5). At y=19s/5+2, R_3>=((19s+10)/(14s+10))³>= (77/57)^3>7/3>rho_3. This y is at least B_2+s+1; hence B_3>=B_2+s+1.

For L>=3 put U=L(s+1)+s−1, a=(s−1)/2, w=U−a, t=w−L. For each pair of opposite centered offsets x,-x, (w²−x²)/(t²−x²)>=(w/t)², and any unpaired central factor equals w/t. Here t=Ls+a, so R_L(U)>=(1+6/(7s))^s>=(143/140)^40>7/3>rho_L. Monotonicity of the first power expression follows by expanding its binomial coefficients, each fixed-degree coefficient nondecreasing with s. Thus B_L−1>=U. For x=(B_L−1)−j, changing L to L+1 and the argument to B_L+s yields the factor comparison
```
(x+s+1)(x−L)−x(x+s−L)=x−L(s+1)>=0.
```
All denominators are positive. Therefore R_(L+1)(B_L+s)>=R_L(B_L−1)>rho_L>rho_(L+1), and B_(L+1)>=B_L+s+1. This together with the base and B_L>=L(s+1) removes the other recurrence branches.

## Centered bounds and guaranteed gain over the old affine cutoff
Write C_L=1/(1−rho_L^(−1/s)), w=LC_L,t=w−L and a=(s−1)/2. One has t>a using (1+1/(s−1))^s>5/2>rho_L. Opposite-offset comparison gives b_L>=a+w. To upper bound put delta=a²/t. For |x|<=a,
```
w²[(t+delta)²−x²] − t²[(w+delta)²−x²]
= (w−t)[2wt delta +(w+t)(delta²−x²)] >=0,
```
since 2wt delta=2w a². The shifted ratios of opposite pairs are therefore at most (w/t)², as is required for the upper bound (the unpaired central ratio also decreases). Thus b_L lies between a+LC_L and a+LC_L+a²/[L(C_L−1)]. For L>=3, C_L−1>s by (1+1/s)^s>7/3>rho_L. Only take integer ceilings after bounding the real crossing.

For the official widths s=40..299, define OldNumer=(1443+ceil(1560/s))*s and m=OldNumer−30. Lean checks m>=1000(s+1) and (s+1)m^s<(2s+1)(m−1000)^s at all 260 s. So R_L at the centered shift w=Lm/1000, t=w−L>=Ls, has unperturbed ratio (w/t)^s<rho_infty<rho_L. The same paired upper-bound comparison gives
```
T_(L+1) <= s+1+ceil(a+Lm/1000+s/(4L)).
```
The old affine threshold was s+ceil(L*OldNumer/1000). Its slope is uniformly 0.030 larger, and the integer improvement is at least two for L>=5100: old minus new >=0.030L−a−s/(4L)−2>1 in this range. These values are within the H2 strip; the old slope is at most 1.482s and B_L>=L(s+1)+s for L>=3. At small L the centered *bound* can be worse than the old affine bound; use their minimum or the exact gate. For example T_5=264 at s=40 remains above the actual H2 case n=224, so the whole strip is not covered.

Lean verifies the rational pair inequalities, shift, recurrence helper and all 260 exact slope certificates; full mathematical argument and transfer through the existing bucket inequality remain paper-side. Independent Python checks all 32,760 prior endpoints and samples L=1,000,000; the old compressed archive is available in the prior PR and identified by the exact uncompressed SHA in verify.py. This is not a new stock official proof; files held locally during cooldown.
