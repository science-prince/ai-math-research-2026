"""Finite d, independent LP search; floating point diagnostic, NOT a proof or encloser."""
import math,time
import numpy as np
from numpy.polynomial import chebyshev as cheb
from scipy.optimize import linprog

def radius(d,delta):
    k=np.arange(1,d)
    D=d-delta/d*np.sum(abs(1/np.tan(np.pi*k/d)))
    return delta**2/(D**2+delta**2)

def poly(d,delta,sweep):
    k=np.arange(d+1)
    A=np.cos(np.pi*k/2).round()
    U=(k*np.sin(np.pi*k/2)).round()
    # Chebyshev angles with points down to distance about 10^-6/d^2.
    xs=np.unique(np.r_[0.,np.cos(np.pi*np.arange(8*d+1)/(8*d)),np.geomspace(1e-6/(d*d),1.,4*d+15),-np.geomspace(1e-6/(d*d),1.,4*d+15)])
    def extrema(c):
        p=cheb.chebder(c)
        pts=[np.array([-1.,0.,1.])]
        for s in [-1,0,1]:
            q=p.copy()
            q[0]-=s*delta
            r=cheb.chebroots(q)
            pts.append(r.real[(abs(r.imag)<1e-7)&(abs(r.real)<1)])
        pts=np.concatenate(pts)
        ys=cheb.chebval(pts,c)
        return pts,np.maximum(ys-1,delta*abs(pts)-ys)
    def search(a=None):
        pts=xs
        for i in range(45):
            V=cheb.chebvander(pts,d)
            obj=A if a is None else -U
            result=linprog(obj,np.vstack([V,-V]),np.r_[np.ones_like(pts),-delta*np.abs(pts)],
                A_eq=None if a is None else A[None,:],b_eq=None if a is None else [a],
                bounds=(None,None),method='highs',
                options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
            if not result.success:return None
            c=result.x
            if a is None:c[1::2]=0
            xx,v=extrema(c)
            viol=max(0,v.max())
            if viol<5e-9:break
            pts=np.unique(np.r_[pts,xx[v>1e-9]])
        # Repair against every numerically found extremum via the constant midpoint law.
        lam=(viol+1e-12)/((1-delta)/2+viol+1e-12)
        c=(1-lam)*c
        c[0]+=lam*(1+delta)/2
        aa,uu=A@c,U@c
        r=aa/(1+(uu/delta)**2/(1-aa))
        assert extrema(c)[1].max()<2e-9
        return float(r),float(aa),float(uu/delta),float(viol)
    cen=search()
    answers=[cen]
    misses=0
    if sweep:
        # In addition to the even minimum-A law sample support A values approaching both endpoints.
        for x in np.unique(np.r_[np.linspace(1/sweep,1-1/sweep,sweep-1),np.geomspace(1e-5,.05,6),1-np.geomspace(1e-5,.05,6)]):
            z=search(cen[0]+(1-cen[0])*x)
            if z is not None:answers.append(z)
            else:misses+=1
    best=min(answers)
    low=radius(d,delta)
    if best[0] < low*(1-2e-6):raise RuntimeError((d,delta,low,best))
    return [d,delta,len(answers),misses,low,cen[0],best[0],best[1],best[2],best[3],max(q[3] for q in answers),best[0]/low]

if __name__=='__main__':
    import csv,sys
    out=csv.writer(sys.stdout)
    out.writerow(['d','delta','LPs','failed','predicted_lower','even_min_r','best_r','best_A','best_T','pre_repair_violation','max_pre_repair_violation','best_over_lower'])
    for d in [1,2,3,4,5,6,7,8,9,10,12,15,16,23,24,31,32]:
        for delta in [.1,.25,.5,.9,.99]:
            out.writerow(poly(d,delta,20))
            sys.stdout.flush()
