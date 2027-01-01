
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=std::uint64_t;
constexpr int D=2520, PH=840, WORDS=14;
constexpr int HIGH=205379000, J=1920;
using Mask=std::array<U,WORDS>;
struct Tab {int l; long long eliminations; std::vector<Mask> allowed;};

int power_mod(int a,int e,int m) {
    int y=1;
    for (int x=a;e>0;e>>=1,x=(int)(1LL*x*x%m)) if (e&1) y=(int)(1LL*y*x%m);
    return y;
}

int main(int argc,char**argv) {
    assert(argc==2);
    auto t=std::chrono::steady_clock::now();
    auto elapsed=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();};
    // An ordinary independent sieve on the *entire* integer axis (not the q-grid).
    std::vector<bool> prime(HIGH,true); prime[0]=prime[1]=false;
    for(int p=2;1LL*p*p<HIGH;++p) if(prime[p])
        for(int n=p*p;n<HIGH;n+=p) prime[n]=false;
    std::vector<int> phase;
    Mask all{};
    for(int e=0;e<D;++e) if (e%6==2 || e%6==4) {
        int k=(int)phase.size(); phase.push_back(e);
        all[k/64]|=(1ULL<<(k%64));
    }
    assert(phase.size()==PH);
    std::vector<Tab> tables;
    for(int l=5;l<=5000;++l) if(prime[l]) {
        std::vector<bool> image(l,false);
        int fx=0;
        for(int x=0;x<l;++x){ image[fx]=true; fx=(fx+3*x*(x+1))%l; }
        Tab t0{l,0,std::vector<Mask>(l,all)};
        for(int a=1;a<l;++a) {
            const int d=power_mod(a,D,l);
            int h;
            if(d==1)h=1;
            else if(1LL*d*d%l==1) h=2;
            else if(1LL*d*d%l*d%l==1) h=3;
            else continue;
            // Direct literal lifts e + D*k, no generator/order factorization.
            for(int e=0,v=1,i=0;e<D;++e,v=v*a%l) if(e%6==2||e%6==4){
                bool kept=false;
                for(int k=0,y=v;k<h;++k,y=y*d%l) if(image[(y+l-a)%l]) {kept=true;break;}
                if(!kept){ t0.allowed[a][i/64]&=~(1ULL<<(i%64)); ++t0.eliminations; }
                ++i;
            }
        }
        if(t0.eliminations)tables.push_back(std::move(t0));
    }
    std::sort(tables.begin(),tables.end(),[](const Tab& a,const Tab& b){
        long long x=a.eliminations*b.l,y=b.eliminations*a.l;
        return x==y?a.l>b.l:x>y;
    });
    std::cout<<"INDEPENDENT_DIRECT_PHASE=2520 ORDINARY_INTEGER_SIEVE=1 MODS="<<tables.size()
             <<" INIT_SECONDS="<<elapsed()<<std::endl;
    std::ofstream sink(argv[1]); assert(sink);
    sink<<"j\tq\tphase2520\n";
    long long count=0,left=0,classes=0,grid=0;
    for(int j=J,q=25+24*J;q<HIGH;++j,q+=24){
        ++grid;
        if(!prime[q])continue;
        ++count;
        Mask acc=all;
        bool live=true;
        for(const auto& t0:tables){
            const auto &v=t0.allowed[q%t0.l];
            U any=0;
            for(int w=0;w<WORDS;++w){acc[w]&=v[w];any|=acc[w];}
            if(!any){live=false;break;}
        }
        if(!live) continue;
        ++left;
        for(int w=0;w<WORDS;++w) {
            U x=acc[w];
            while(x) {
                int bit=__builtin_ctzll(x);
                sink<<j<<"\t"<<q<<"\t"<<phase[w*64+bit]<<"\n";
                ++classes;
                x&=x-1;
            }
        }
    }
    std::cout<<"GRID="<<grid<<" PRIME="<<count<<" COMPOSITE="<<(grid-count)
             <<" RESIDUAL_LANES="<<left<<" CLASSES="<<classes
             <<" TOTAL_SECONDS="<<elapsed()<<std::endl;
}
