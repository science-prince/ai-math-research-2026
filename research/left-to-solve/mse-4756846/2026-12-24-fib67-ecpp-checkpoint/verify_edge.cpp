// An independent exact arithmetic check of one conditional primality edge.
#include <gmpxx.h>
#include <iostream>
#include <optional>
#include <stdexcept>
#include <string>
using Z=mpz_class;
struct Pj { Z x,y,z; };
struct Pa { Z x,y; };
using J=std::optional<Pj>; using A=std::optional<Pa>;
static Z N, ca;
static Z mod(const Z &x) { Z y; mpz_fdiv_r(y.get_mpz_t(),x.get_mpz_t(),N.get_mpz_t()); return y; }
static Z sq(const Z &x) {return mod(x*x);}
static Z cb(const Z &x) {return mod(sq(x)*x);}
static bool unit(const Z &x) {
  Z d; mpz_gcd(d.get_mpz_t(),x.get_mpz_t(),N.get_mpz_t()); return d==1;
}
static Z inv(const Z &x) {
  Z y; if(!mpz_invert(y.get_mpz_t(),x.get_mpz_t(),N.get_mpz_t())) throw std::runtime_error("nonunit");
  return y;
}
static A ad(A u,A v) {
  if (!u) return v;
  if (!v) return u;
  auto [x,y]=*u; auto [U,V]=*v;
  Z t;
  if (x==U) {
    if (!mod(y+V)) return {};
    if(y!=V) throw std::runtime_error("ambiguous collision");
    t=mod((3*sq(x)+ca)*inv(2*y));
  } else t=mod((y-V)*inv(x-U));
  Z p=mod(sq(t)-x-U);
  return Pa{p,mod(t*(x-p)-y)};
}
static J jd(J u,J v) {
  if(!u) return v;
  if(!v) return u;
  auto [X,Y,L]=*u;
  auto [U,V,R]=*v;
  Z t=mod(X*sq(R)), w=mod(U*sq(L));
  Z r=mod(Y*cb(R)), s=mod(V*cb(L));
  Z h,f,T;
  if(t==w) {
    if(!mod(r+s)) return {};
    if(r!=s) throw std::runtime_error("ambiguous projective collision");
    h=mod(2*Y); f=mod(3*sq(X)+ca*sq(sq(L)));
    T=mod(L*h); t=X; w=X; r=Y;
  } else {
    h=mod(t-w); f=mod(r-s); T=mod(mod(L*R)*h);
  }
  if(!unit(T)) throw std::runtime_error("bad denominator under reduction");
  Z x=mod(sq(f)-(t+w)*sq(h));
  Z y=mod(f*(t*sq(h)-x)-r*cb(h));
  return Pj{x,y,T};
}
template<class PT,class Plus>
static PT mul(const Z &e,PT P,Plus plus,bool logging=false) {
  PT Q{};
  size_t k=0;
  for(char b:e.get_str(2)) {
    Q=plus(Q,Q);
    if(b=='1') Q=plus(Q,P);
    if(logging&&++k%1000==0) std::cerr<<"replayed bits="<<k<<"\n";
  }
  return Q;
}
int main() {
  Z t,s,x,y;
  if(!(std::cin>>N>>t>>s>>ca>>x>>y)) return 2;
  Z f=0,g=1;
  for(int k=0;k<219;k++) {Z h=f+g; f=g; g=h;}
  Z ef,eg; mpz_pow_ui(ef.get_mpz_t(),f.get_mpz_t(),67); mpz_pow_ui(eg.get_mpz_t(),g.get_mpz_t(),67);
  if((ef+eg)!=N*(f+g)) return 3;
  Z m=N+1-t, q=m/s;
  if(s<=0||s*q!=m||t*t>=4*N||(q-1)*(q-1)<=4*N||q>=N) return 4;
  Z b=mod(y*y-x*x*x-ca*x);
  if(!unit(2*y)||!unit(6*(4*ca*ca*ca+27*b*b))) return 5;
  A ap=Pa{x,y};
  J jp=Pj{x,y,1};
  A r=mul(s,ap,ad);
  J R=mul(s,jp,jd);
  if(!r||!R) return 6;
  Z iz=inv(R->z);
  if(r->x!=mod(R->x*sq(iz))||r->y!=mod(R->y*cb(iz))) return 7;
  if(mul(q,R,jd,true)) return 8;
  std::cout<<"N_bits="<<mpz_sizeinbase(N.get_mpz_t(),2)<<" q_bits="<<mpz_sizeinbase(q.get_mpz_t(),2)<<" s_bits="<<mpz_sizeinbase(s.get_mpz_t(),2)<<"\n";
  std::cout<<"verified exact point/order arithmetic and size guard, CONDITIONAL on q.Prime\n";
}
