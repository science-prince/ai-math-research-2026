#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
static U pop(U x) { return __builtin_popcountll(x); }
static U first(U x) { assert(x); return __builtin_ctzll(x); }
static bool bit(const std::vector<U>& a,U i) {return (a.at(i/64)>>(i%64))&1U;}
static void drop(std::vector<U>& a,U i) {a.at(i/64)&=~(U(1)<<(i%64));}
static U upto(unsigned i) {return i==63?~U(0):(U(1)<<(i+1))-1;}

int main(int argc,char** argv) {
  const U limit = argc>1 ? std::stoull(argv[1]) : 2000000000ULL;
  if (limit<100 || limit>2000000000ULL || limit%2) throw std::invalid_argument("even limit in [100,2e9]");
  const U kmax=limit/2, wmax=kmax/64;
  std::vector<U> prime(wmax+1,~U(0));
  prime.back()&=kmax%64==0 ? 0 : upto((kmax-1)%64);
  drop(prime,0);
  for(U p=3;p*p<=limit;p+=2) if(bit(prime,(p-1)/2))
    for(U m=p*p;m<=limit;m+=2*p) drop(prime,(m-1)/2);
  std::vector<U> qs;
  for(U q=3;q*q<=limit;q+=2) if(bit(prime,(q-1)/2)) qs.push_back(q);
  std::vector<U> live(wmax+1);
  U masks[3]{};
  for(U k=0;k<3;++k) for(U b=0;b<64;++b) if((k+b)%3!=2) masks[k]|=U(1)<<b;
  for(U w=0;w<=wmax;++w) live[w]=masks[w%3];  // 64 = 1 mod 3
  live.back()&=upto(kmax%64);
  drop(live,0);
  for(U i=1;2*i*i<=kmax;++i) drop(live,2*i*i);
  std::vector<std::uint32_t> active;
  active.reserve(wmax+1);
  U eligible=0;
  for(U w=0;w<=wmax;++w) if(live[w]) {active.push_back(w);eligible+=pop(live[w]);}
  assert(bit(live,3));
  drop(live,3);                 // q=2, p=2: the only even case using q=2.
  std::cout<<"limit "<<limit<<" eligible "<<eligible<<"\n";
  std::cout<<"q 2 1 6\n";
  U total=1;
  for(U q:qs) {
    const U s=(q*q+1)/2, sw=s/64, sb=s%64;
    U count=0, keep=0, first_k=0;
    for(U w:active) {
      U p=0;
      if(w>=sw) {
        p=prime[w-sw]<<sb;
        if(sb && w>sw) p|=prime[w-sw-1]>>(64-sb);
      }
      U hit=live[w]&p;
      if(hit) {
        if(!count) first_k=w*64+first(hit);
        count+=pop(hit);
      }
      live[w]&=~p;
      if(live[w]) active[keep++]=w;
    }
    active.resize(keep);
    if(count) std::cout<<"q "<<q<<" "<<count<<" "<<2*first_k<<"\n";
    total+=count;
  }
  U holes=0;
  for(U w:active) {
    U x=live[w];
    while(x) {
      U k=w*64+first(x);
      assert(k>0 && k<=kmax && k%3!=2);
      std::cout<<"hole "<<2*k<<"\n";
      x&=x-1;++holes;
    }
  }
  std::cout<<"represented "<<total<<" holes "<<holes<<"\n";
  assert(holes+total==eligible);
}
