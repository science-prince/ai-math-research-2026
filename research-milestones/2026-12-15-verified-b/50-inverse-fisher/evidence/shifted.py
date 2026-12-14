"""Independent finite checks of the interpolation formula, shifted sums, and amplitude construction.
No continuum assertion follows from tests. Uses 70-decimal scalar arithmetic and NumPy arrays."""
import math
import numpy as np
import mpmath as mp
import csv
mp.mp.dps=70
M=mp.mpf
pi=mp.pi
cot=mp.cot
def test_shifts():
    worst=0
    tested=0
    smallest=mp.inf
    for d in [1,2,3,4,7,8,15,16,31,32,49,50]:
        C=sum(abs(cot(pi*j/d))/d for j in range(1,d))
        for phi in map(M,['1e-9','.05','.42','1.5','2.75','3.14']):
            A=mp.sin(phi/2)**2
            B=1-A
            # Arbitrary full-degree cosine/sine coefficients. Q(0)=0; no positivity
            # hypothesis needed for the signed identity. Separately test the cotangent step.
            c=[mp.sin(k*M('.71'))/k for k in range(1,d+1)]
            s=[mp.cos(k*M('1.3'))/k for k in range(1,d+1)]
            def P(x):return A+sum(c[k-1]*(mp.cos(k*x)-1)+s[k-1]*mp.sin(k*x) for k in range(1,d+1))
            roots=[(j*pi-phi)/d for j in range(2*d)]
            actual=sum((k+1)*s[k] for k in range(d))
            rhs=d*mp.sqrt(A*B)-mp.sin(phi)/(4*d)*sum((-1)**j*(P(x)-(j%2))/mp.sin(x/2)**2 for j,x in enumerate(roots))
            worst=max(worst,abs(actual-rhs))
            shifted=sum(abs(cot(roots[2*j]/2)) for j in range(d))/d
            gap=shifted-C-mp.sqrt(B/A)
            smallest=min(smallest,gap)
            assert gap>-M('1e-40') and abs(actual-rhs)<M('1e-40')
            tested+=1
    print('arbitrary signed interpolation tests',tested,'worst absolute residual',mp.nstr(worst,7),'minimum shift gap',mp.nstr(smallest,7))
def logfit():
    # Compare exact finite sums to independent integral asymptotics.
    k=math.pi
    with open('shift.csv','w') as f:
        out=csv.writer(f)
        out.writerow(['d','phi','normalized_shift_minus_singular','residual_after_subtracting_log','estimated_dyadic_log_coefficient','target'])
        for phi in [1e-5,.1,1.2,2.5,3.14]:
            for parity in [0,1]:
                prev=None
                for q in [8,10,12,14,16,18,20]:
                    d=2**q+parity
                    shift=np.abs(1/np.tan(np.pi*(np.arange(1,d)-phi/(2*k))/d)).sum()/d
                    slope=0 if prev is None else (shift-prev[1])/math.log(d/prev[0])
                    out.writerow([d,phi,shift,shift-2/k*math.log(d),slope,2/k])
                    prev=(d,shift)
                assert abs(slope-2/k)<2e-5
    print('cotangent shifts tested at 70 even+odd sizes; terminal slopes agree with 2/pi within 2e-5')
def amp(n,delta):
    h=1-(1-delta)/n
    N=n//2
    a=delta/(2*math.pi*h)
    # Recurrence from z F'(z)=F(z)*a*sum(z^j/j).
    w=np.zeros(N+1)
    w[0]=math.exp(-a*math.pi**2/6)
    invj=1/np.arange(1,N+1)
    for j in range(1,N+1):w[j]=a*(w[j-1::-1]@invj[:j])/j
    tail=1-w.sum()
    assert -1e-13<=tail<=8/(9*N)
    w[0]+=tail
    w=w*(1-160/n)+(160/n)/(N+1)
    mu=w@(n-2*np.arange(N+1))**2
    M=n*n-4*a*n*invj.sum()-160*n
    A=(1+3/n)*delta**2/(4*M)
    assert w.min()>=0 and abs(w.sum()-1)<1e-12 and mu>=M>n*n/2
    # Dense FFT grid plus independent samples near origin on the inverse-degree-squared scale.
    size=256*n
    theta=np.pi*np.arange(size//2+1)/size
    F=np.fft.fft(w,n=size)[:size//2+1]
    j=(theta>=np.pi/(2*n))
    err=max(abs(F[j])-np.exp(-a*theta[j]*(np.pi-theta[j])))
    assert err<1e-12
    y=(np.exp(1j*n*theta)*F).real
    s=A+(h-A)*(1-np.cos(theta)**4*y*y)
    f=s-delta*np.sin(theta)
    # Near zero use an identity avoiding subtractive cancellation.
    x=np.r_[np.linspace(0.,8/n**2,201),np.geomspace(delta/(100*n*n),np.pi/(2*n),301)]
    t=np.sin(x)
    z=2*(np.sin(x[:,None]*(n-2*np.arange(N+1))/2)**2)@w
    g=A+(h-A)*(t*t*(2-t*t)+(1-t*t)**2*z*(2-z))-delta*t
    assert f.min()>0 and g.min()>0 and s.max()<1
    return [n,delta,tail,mu,M,A,err,f.min(),g.min(),1-s.max(),len(theta)+len(x)]
def test_amp():
    with open('amplitude.csv','w') as f:
        out=csv.writer(f)
        out.writerow(['n','delta','tail','mu','M','A','max_envelope_error','min_fft_floor_margin','min_near_floor_margin','min_ceiling_margin','sample_count'])
        cases=points=0
        for n in [512,513,1001,2048,4095,8192]:
            for delta in [.001,.1,.25,.5,.99,.999999]:
                r=amp(n,delta)
                out.writerow(r);cases+=1;points+=r[-1]
    print('amplitude tests',cases,'sampled arguments',points)
if __name__=='__main__':
    test_shifts()
    logfit()
    test_amp()
