#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using i64 = int64_t;
using Tri = std::array<int,3>;
int mod(i64 a,int p){int r=int(a%p);return r<0?r+p:r;}
Tri mul(const Tri&a,const Tri&b,int p,int t){
 const i64 c3=i64(a[1])*b[2]+i64(a[2])*b[1],c4=i64(a[2])*b[2];
 return {mod(i64(a[0])*b[0]+t*c3,p),
         mod(i64(a[0])*b[1]+i64(a[1])*b[0]+c3+t*c4,p),
         mod(i64(a[0])*b[2]+i64(a[1])*b[1]+i64(a[2])*b[0]+c4,p)};
}
Tri power(int p,int t){
 Tri x={0,1,0},r={1,0,0};
 for(int n=p;n;n>>=1,x=mul(x,x,p,t)) if(n&1)r=mul(r,x,p,t);
 return r;
}
bool reject(int p,int t){
 const auto v=power(p,t);
 const i64 a=v[0],b=v[1]-1,c=v[2],w=mod(a+c,p),z=mod(b+t*c,p);
 // Keep all factors below O(p^2) before the determinant convolution.
 const bool bounded=mod(a*(w*w-b*z)+t*c*(z*c-b*w)+t*b*(b*b-c*w),p)!=0;
 using wide=__int128_t;
 const wide A=a,B=b,C=c,T=t,W=A+C,Z=B+T*C;
 const bool reference=(A*(W*W-B*Z)+T*C*(Z*C-B*W)+T*B*(B*B-C*W))%p!=0;
 assert(bounded==reference);
 return bounded;
}
int main(){
 constexpr int limit=6997;
 auto start=std::chrono::steady_clock::now();
 std::vector<char> prime(limit+1,true);prime[0]=prime[1]=false;
 for(int p=2;p*p<=limit;++p)if(prime[p])for(int x=p*p;x<=limit;x+=p)prime[x]=false;
 long long checks=0, rootless=0; int count=0;
 for(int p=2;p<=limit;++p)if(prime[p]){
  ++count;
  std::vector<char> image(p,false);
  for(int x=0;x<p;++x) image[mod(i64(x)*x*x-x,p)]=true;
  for(int t=0;t<p;++t){const bool r=reject(p,t);if(r==bool(image[t])){std::cerr<<"First mismatch p="<<p<<" t="<<t<<"\n"; return 2;} rootless+=r;++checks;}
 }
 std::cout<<"PRIME_MODULI="<<count<<" MAX_MODULUS="<<limit<<" ROOT_MEMBERSHIP_PAIRS="<<checks
 << " ROOTLESS="<<rootless<<" MISMATCH=0 ELAPSED_S="
 <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}

