#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using I = long long;
int main(){
  for(I W:std::array<I,8>{2,6,30,210,2310,30030,510510,9699690}){
    I n=8,a=23,loss=0,localn=n,locala=a,maxScaled=0,argMax=8;
    I l=0,p=0; std::map<I,std::pair<I,I>> seen;
    std::vector<std::array<I,3>> records;
    while(!seen.count(a%W)){
      I from=a%W; seen[from]={n,loss}; const I before=loss;
      for(I i=0;i<W;++i){
        const I top=a+n;
        a=top; while(std::gcd(a,W)>1) --a;
        loss+=top-a; ++n;
      }
      records.push_back({from,a%W,loss-before});
      assert(records.size()<=100);
    }
    const auto [oldN,oldLoss]=seen.at(a%W);
    l=n-oldN;p=loss-oldLoss;
    const I d=std::gcd(l,p);l/=d;p/=d;
    I currentLoss=0;
    while(localn<n){
      const I top=locala+localn;
      for(locala=top;std::gcd(locala,W)>1;--locala){}
      currentLoss+=top-locala;
      ++localn;
      const I calc=p*(localn-8)-l*currentLoss;
      if(calc>maxScaled){maxScaled=calc;argMax=localn;}
    }
    assert(locala==a&&currentLoss==loss);
    std::cout<<"{\"W\":"<<W<<",\"entry\":"<<(oldN-8)/W<<",\"period\":"<<n-oldN
             <<",\"cycleLoss\":"<<loss-oldLoss<<",\"slope\":["<<p<<","<<l<<"],\"worstTerm\":[";
    const I de=std::gcd(maxScaled,l);
    std::cout<<maxScaled/de<<","<<l/de<<"],\"worstAt\":"<<argMax<<",\"blocks\":[";
    for(std::size_t i=0;i<records.size();++i){
      if(i)std::cout<<",";
      const auto [x,y,z]=records[i];
      std::cout<<"["<<x<<","<<y<<","<<z<<"]";
    }
    std::cout<<"]}"<<std::endl;
  }
}
