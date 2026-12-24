#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=std::uint64_t;
struct Stat { U count=0, min_at=0; };
bool trial(U n,const std::vector<U>& ps) {
    if(n<2) return false;
    for(U p:ps) {
        if(p*p>n) break;
        if(n%p==0) return false;
    }
    return true;
}
int main(int argc,char** argv) {
    U B=argc>1?std::stoull(argv[1]):2000000000ULL;
    U qmax=argc>2?std::stoull(argv[2]):2011ULL;
    if(B<100 || B>2000000000ULL || B%2 || qmax<3 || qmax>4096 || qmax*qmax>B)
        throw std::invalid_argument("bounded limits: even B in [100,2e9], and 3<=qmax<=min(4096,sqrt(B))");
    std::vector<U> base{2};
    for(U z=3;z*z<=B;z+=2) if(trial(z,base)) base.push_back(z);
    std::vector<U> qs;
    for(U q:base) if(q<=qmax) qs.push_back(q);
    std::vector<Stat> result(base.size());
    std::vector<U> squares,holes;
    for(U x=2;x*x<=B;x+=2) squares.push_back(x*x);
    U sqi=0,eligible=0,represented=0;
    // Segment endpoints L,H are both even. A byte represents each odd p in the
    // expanded window, not an even target n. No shifts or compiled certificate.
    constexpr U STEP=U(1)<<23;
    for(U L=2;L<=B;L+=STEP) {
        U H=std::min(B,L+STEP-2);
        U low = L>qmax*qmax+3 ? L-qmax*qmax : 3;
        if(low%2==0) ++low;
        std::vector<std::uint8_t> good((H-low+1)/2,1);
        for(U p:base) {
            if(p==2) continue;
            U at=std::max(p*p,((low+p-1)/p)*p);
            if(at%2==0) at+=p;
            for(U m=at;m<H;m+=2*p) good[(m-low)/2]=0;
        }
        for(U n=L;n<=H;n+=2) {
            bool square=(sqi<squares.size() && n==squares[sqi]);
            if(square) ++sqi;
            if(square || n%3==1) continue;
            ++eligible;
            unsigned i=0;
            if(n!=6) {
                i=1;  // for q=2 the other prime must also be 2
                for(;i<qs.size();++i) {
                    U t=qs[i]*qs[i];
                    if(t+3>n) {i=unsigned(qs.size());break;}
                    U p=n-t;
                    assert(p>=low);
                    if(good[(p-low)/2]) break;
                }
            }
            if(i==qs.size()) {
                // The cutoff never certifies an exception. Independently test
                // all larger q and ordinary prime candidates by trial division.
                for(;i<base.size() && base[i]*base[i]+3<=n;++i)
                    if(trial(n-base[i]*base[i],base)) break;
                if(i==base.size() || base[i]*base[i]+3>n) {
                    holes.push_back(n); continue;
                }
            }
            ++represented;
            if(!result[i].count) result[i].min_at=n;
            ++result[i].count;
        }
    }
    std::cout<<"limit "<<B<<" eligible "<<eligible<<"\n";
    for(unsigned i=0;i<base.size();++i)
        if(result[i].count)std::cout<<"q "<<base[i]<<" "<<result[i].count<<" "<<result[i].min_at<<"\n";
    for(U n:holes)std::cout<<"hole "<<n<<"\n";
    std::cout<<"represented "<<represented<<" holes "<<holes.size()<<"\n";
    assert(eligible==represented+holes.size());
}
