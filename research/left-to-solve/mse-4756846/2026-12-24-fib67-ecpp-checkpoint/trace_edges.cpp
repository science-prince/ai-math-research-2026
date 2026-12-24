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

static J replay_projective(const Z &k,J U,size_t width) {
  const std::string bits=k.get_str(2);
  const size_t m=(bits.size()+width-1)/width;
  std::cout<<m<<"\n";
  J A;
  for(size_t i=0;i<bits.size();) {
    std::string b=bits.substr(i,width);
    for(char x:b) {
      A=jd(A,A);
      if(x=='1') A=jd(A,U);
    }
    i+=b.size();
    std::cout<<b<<" ";
    if(A) std::cout<<A->x<<" "<<A->y<<" "<<A->z<<"\n";
    else std::cout<<"none\n";
  }
  return A;
}
int main(int argc,char **argv) {
  if(argc!=2) return 90;
  size_t width=std::stoul(argv[1]);
  if(width<1||width>5000) return 91;
  Z t,s,x,y;
  while(std::cin>>N>>t>>s>>ca>>x>>y) {
    Z m=N+1-t, q=m/s;
    if(s<=0||s*q!=m||t*t>=4*N||(q-1)*(q-1)<=4*N||q>=N) return 4;
    Z b=mod(y*y-x*x*x-ca*x);
    if(!unit(2*y)||!unit(6*(4*ca*ca*ca+27*b*b))) return 5;
    std::cout<<"ROW "<<N<<" "<<q<<"\n";
    J S=replay_projective(s,Pj{x,y,1},width);
    if(!S) return 6;
    if(replay_projective(q,S,width)) return 8;
    std::cout<<"ENDROW\n";
    if(!std::cout) return 92;
  }
  return std::cin.eof() ? 0 : 93;
}
