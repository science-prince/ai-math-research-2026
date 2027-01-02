#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
int main(){
  constexpr int Q=205379000,J=2944,W=8554514,B=524288;
  std::vector<bool> prime(Q,true);prime[0]=prime[1]=false;
  for(int d=2;1LL*d*d<Q;++d)if(prime[d])for(int r=d*d;r<Q;r+=d)prime[r]=false;
  int eligible=0;
  for(int k=0;k<(W+B-1)/B;++k){
    std::ifstream f("block"+std::to_string(k)+".bits",std::ios::binary);assert(f);
    std::vector<unsigned char> bytes(B/8);
    assert(f.read(reinterpret_cast<char*>(bytes.data()),bytes.size()));
    for(int t=0;t<B && k*B+t<W;++t){
      int q=25+24*(J+k*B+t); assert(q<Q);
      const bool yes=(bytes[t/8]>>(t%8))&1;
      assert(prime[q]==yes);eligible+=yes;
    }
  }
  assert(eligible==1418179);
  std::cout<<"LOW_INDEX="<<J<<" WIDTH="<<W<<" PRIME_LANES="<<eligible<<" MISMATCH=0\n";
}
