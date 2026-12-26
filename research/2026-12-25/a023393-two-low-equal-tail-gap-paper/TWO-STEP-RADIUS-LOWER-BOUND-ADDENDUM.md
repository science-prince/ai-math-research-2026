# A two-step sixth-turn radius bound strengthens the robust seven-ray exclusion

Continuation of V619, with the same hypotheses on the two low and four medium radii but no upper bound assumed on the seventh radius. The conclusion is a rigorous lower bound, not a claim that the bound is attained.

Let two smallest antipodal radii lie in [141/100,71/50], let four further radii be at most 16/5, and let h be the greatest seventh radius. Then
  h >= (141 + sqrt(420357))/200 > 3.945.
In particular the entire high-shell cap range h<3.796 is excluded within this rectangular family (not outside it).

The V619 geometry through its medium-gap argument did not use any upper bound on h. It shows that each medium phase is within pi/6 of one of the low phases, and the greatest cyclic gap between consecutive medium phases is <=pi/3. Consequently the phase of the seventh ray is within pi/6 of one of the medium phases.

For a pair at projective phase distance <=pi/6 with radii x<=y and x<=4, nonoverlap requires Q(x,y)>=cos(pi/6)=sqrt(3)/2. Solve the resulting quadratic in y:
  y^2 - sqrt(3) x y + x^2 - 4 >= 0.
Its smaller root is strictly less than x for x>0, so the larger radius satisfies
  y >= F(x) := (sqrt(3) x + sqrt(16-x^2))/2.
On [0,2 sqrt(3)] the function F increases: the derivative is (sqrt(3)-x/sqrt(16-x^2))/2, nonnegative on that interval. Both the low interval and the allowed medium radii up to 16/5 are in that interval. Therefore every medium radius is >=F(141/100), and h>=F(F(141/100)), using one of the medium phases near the final ray. The inner value is again in the monotonic interval; for x in [0,2], alpha=acos(x/4) lies in [pi/3,pi/2], so
  F(x)=4 cos(alpha-pi/6),  F(F(x))=4 cos(alpha-pi/3)
      = (x + sqrt(3)*sqrt(16-x^2))/2.
This gives the stated radical exactly. To certify >3.945, use 648^2=419904<420357; 649^2=421201 gives the upper localization <3.95. These are exact integer inequalities and the underlying V619 phase bounds have their separate V623 rational controls.

This proof uses only the geometric lower part of V619 and strengthens its last cap check. It has no implication for arbitrary low radii and no Lean or official adjudication claim.
