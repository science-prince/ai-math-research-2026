
namespace CubicBivariate750ExactLean

open CubicDeterminantConstants (expLo expHi)

def t0 : Rat := 750
def x0 : Rat := 331/50
def m0 : Rat := 13300
def K0 : Rat := 11100
def L : Rat := 6
def delta : Rat := 601/200
def rho : Rat := 129/10
def mu : Rat := 103/200
def c0 : Rat := 3953/500
def r0 : Rat := 53/8
def s0 : Rat := 22911/200000
def g : Rat := 1689/10000
def rPlus : Rat := r0+1/x0
def sPlus : Rat := s0+L/m0
def Q0 : Rat := rPlus*sPlus*c0/L
def logGamma0 : Rat := 889/50
def logRho0 : Rat := 2557/1000
def scaleSlack : Rat := 3951/500
def sigma : Rat := 1-(1-mu)^2/2
def expCost : Rat := g*L*c0*(rPlus*rho*delta/t0+sPlus*(4+rho*delta/t0/x0))

theorem root_and_first_log_endpoints :
    expHi 331 50<t0 ∧
    1<(1000002:Rat)/1000000*(1-1/t0^2) ∧
    1+1/(3*t0^2)<(1000001:Rat)/1000000 ∧
    ((1000002:Rat)/1000000)/t0<1/749 ∧
    3*((1000002:Rat)/1000000)/(1-1/749)<delta := by decide +kernel

theorem lambda_and_gamma_endpoints :
    3*((1000001:Rat)/1000000)/(1-((1000001:Rat)/1000000)/t0^13)<4 ∧
    2<t0^15 ∧
    5/t0^13<1/1000 ∧
    expHi 889 50<t0^3/8 ∧
    m0<(3*logGamma0-1/1000)*t0/delta := by decide +kernel

theorem actual_rank_and_ceiling_endpoints :
    L/c0<r0*s0 ∧ 1<Q0 ∧ Q0<(6*g)^2 ∧ rPlus<7 ∧ sPlus<1 ∧
    K0<m0*x0/c0 ∧ L/c0+L/(m0*x0)<1 := by decide +kernel

theorem band_and_mu_endpoints :
    Q0-1+2*sPlus*c0/(L*x0)<8/100 ∧
    1/(4*(K0-1))<3/100000 ∧
    315/1000<CubicBivariateTaylor.twentyBandGain ∧
    1/3<mu ∧ mu<1 ∧ sigma=70591/80000 := by decide +kernel

theorem two_log_radius_endpoints :
    scaleSlack/(mu*L)=1317/515 ∧
    rho<expLo 1317 515 ∧ expHi 2557 1000<rho ∧
    ((67:Rat)/10)/m0 < 1-scaleSlack/c0 ∧ 5*g*L*7/2<20 := by decide +kernel

theorem unbounded_error_endpoints :
    20<expLo 3 1 ∧ m0<expLo 10 1 ∧ 10<(38/25)*x0 ∧ x0<expLo 2 1 ∧ 4<x0 ∧
    scaleSlack+3+(2-(67/10)+(38/25))*x0<0 := by decide +kernel

theorem determinant_growth_endpoints :
    K0<expLo 47 5 ∧ (47/5)+(1/2)<(1/1000)*K0 ∧
    c0/2*(r0+sPlus/x0)<expLo 3269 1000 ∧ L*K0<expLo 56 5 ∧
    2*(56/5)/K0+2/(L*K0^2)<21/10000 := by decide +kernel

theorem final_normalized_constants :
    expCost<13/2 ∧
    (21/10000)+(477/100)-(315/1000)+(13/2)<(sigma*L-1)*logRho0 ∧
    (sigma*L-1)*logRho0=(439223561:Rat)/40000000 := by decide +kernel

theorem exact_cube_cutoff : 750^3=421875000 := by decide +kernel


theorem exact_six_phase_exponent_gap (K : Nat) (hK : 0<K) :
    160000*((List.finRange (K*6)).map CubicCanonicalArchCapacity.rowDegree).sum+
      2061276*K^2=CubicActualMajorant.gapThreshold (K*6) := by
  let P := ((List.finRange (K*6)).map CubicCanonicalArchCapacity.rowDegree).sum
  have hp : 2*P=(K-1)*(K*6) :=
    CubicCanonicalArchCapacity.canonical_total_degree hK (by decide : 0<6)
  have ep : 160000*P=80000*((K-1)*(K*6)) := by omega
  have hsub : (K-1).succ=K := by omega
  have sum : (K-1)*(K*6)+(K*6)=K*(K*6) := by rw [←Nat.succ_mul,hsub]
  have t : 160000*P+2061276*K^2+80000*(K*6)=70591*(K*6)^2 := by
    rw [ep]
    calc
      _ = 80000*((K-1)*(K*6)+(K*6))+2061276*K^2 := by grind only
      _ = _ := by rw [sum]; grind only
  change 160000*P+2061276*K^2=70591*(K*6)^2-80000*(K*6)
  rw [←t,Nat.add_sub_cancel]

#print axioms root_and_first_log_endpoints
#print axioms lambda_and_gamma_endpoints
#print axioms actual_rank_and_ceiling_endpoints
#print axioms band_and_mu_endpoints
#print axioms two_log_radius_endpoints
#print axioms unbounded_error_endpoints
#print axioms determinant_growth_endpoints
#print axioms final_normalized_constants
#print axioms exact_cube_cutoff
#print axioms exact_six_phase_exponent_gap

end CubicBivariate750ExactLean
