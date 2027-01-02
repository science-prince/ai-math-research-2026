#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
int main(){
  constexpr int cut=5000;
  std::vector<bool> sieve(cut+1,true);sieve[0]=false;sieve[1]=false;
  for(int d=2;d*d<=cut;++d)if(sieve[d])for(int x=d*d;x<=cut;x+=d)sieve[x]=false;
  std::ifstream in("images.tsv");assert(in);
  std::int64_t inputs=0,marked=0;
  int primes=0;
  for(int l=5;l<=cut;++l)if(sieve[l]){
    int p;std::string num;assert(in>>p>>num);
    assert(l==p && num.substr(0,2)=="0x");
    std::vector<bool> residues(l);int f=0;
    for(int a=0;a<l;++a){
      assert(f==(1LL*a*(a-1)*(a+1))%l);residues[f]=true;
      f=(f+3LL*a*(a+1))%l;++inputs;
    }
    for(int idx=0;idx<4*((int)num.size()-2);++idx){
      char c=num[num.size()-1-idx/4];
      int n=c>='a'?c-'a'+10:c-'0';
      bool bit=((n>>(idx%4))&1);
      assert(bit==(idx<l&&residues[idx]));marked+=bit;
    }
    for(int idx=4*((int)num.size()-2);idx<l;++idx)assert(!residues[idx]);
    ++primes;
  }
  std::string s;assert(!(in>>s));assert(primes==667);
  std::cout<<"MODULI="<<primes<<" INPUTS="<<inputs<<" PRESENT_VALUES="<<marked<<" MISMATCH=0\n";
}
