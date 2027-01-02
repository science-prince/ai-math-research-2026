
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
int pmod(int q,int m,int l) {
    int r=1;
    for(int a=q%l;m>0;m/=2,a=int(1LL*a*a%l))
        if(m&1)r=int(1LL*r*a%l);
    return r;
}
int main(int argc,char**argv) {
    assert(argc==3);
    std::ifstream residual(argv[1]),tails(argv[2]);
    assert(residual&&tails);
    std::string buf;
    std::getline(residual,buf);
    std::set<std::tuple<int,int,int>> all;
    for(int j,q,e;residual>>j>>q>>e;){
        assert(j>=1920&&j<8557458&&q==25+24*j&&e>=0&&e<2520&&(e%6==2||e%6==4));
        assert(all.emplace(j,q,e).second);
    }
    std::map<std::tuple<int,int,int>,std::pair<int,std::set<int>>> verified;
    long long branches=0,lifts=0,roots=0;
    for(int j,q,e,g,b,l,h;tails>>j>>q>>e>>g>>b>>l>>h;){
        const auto k=std::make_tuple(j,q,e);
        assert(all.count(k)==1&&g>0&&b>=0&&b<g&&l>1&&h>0&&h%g==0&&pmod(q,2520*h,l)==1);
        auto [i,newKey]=verified.emplace(k,std::make_pair(g,std::set<int>{}));
        assert(i->second.first==g&&i->second.second.insert(b).second);
        ++branches;
        for(int u=0;u<h/g;++u){
            const int value=pmod(q,e+2520*(b+g*u),l);
            ++lifts;
            for(int a=0;a<l;++a){
                assert((1LL*a*a%l*a+(q%l))%l!=(value+a)%l);
                ++roots;
            }
        }
    }
    assert(verified.size()==all.size());
    for(const auto& x:verified)assert(x.second.first==(int)x.second.second.size());
    const auto gap=all.size()-verified.size();
    std::cout<<"EXPECTED_CLASSES="<<all.size()<<" VERIFIED_CLASSES="<<verified.size()
             <<" BRANCHES="<<branches<<" LIFTS="<<lifts<<" LITERAL_CUBIC_CHECKS="<<roots
             <<" MISSING="<<gap<<"\n";
}
