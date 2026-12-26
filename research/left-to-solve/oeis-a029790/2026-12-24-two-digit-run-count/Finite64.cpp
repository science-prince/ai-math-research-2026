#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <string>
#include <vector>
#include <gmpxx.h>
using Z = mpz_class;
using U = std::uint64_t;
constexpr int W = 39;
constexpr int L = 64;
constexpr U M = 1000000000ULL;
using P = std::array<int,2>;

bool accepted(const std::string& s, P d){
    auto x=static_cast<char>('0'+d[0]), y=static_cast<char>('0'+d[1]);
    return s.find(x)==std::string::npos && s.find(y)==std::string::npos;
}
bool possible(const Z& lo, const Z& hi, P d){
    std::string s=lo.get_str(), t=hi.get_str(); 
    if (s.size()!=t.size()) return true;
    std::size_t i=0;
    for (;i<s.size();++i) if(s[i]=='0'+d[0] || s[i]=='0'+d[1])break;
    if (i==s.size()) return true;
    bool found=false;
    for (;;) {
        for (int c=s[i]-'0'+1;c<=9;++c){
            if (c==d[0] || c==d[1]) continue;
            s[i]=static_cast<char>('0'+c); found=true;break;
        }
        if(found || i==0) break;
        --i;
    }
    if(!found) return false;
    char least=(d[0]==0 ? '1' : '0'); 
    std::fill(s.begin()+static_cast<std::ptrdiff_t>(i+1),s.end(),least);
    return s<=t;
}
U rem(const Z& x, U m) { return mpz_fdiv_ui(x.get_mpz_t(),static_cast<unsigned long>(m)); }
struct Ball { Z s; U x,y,c,d; };

int main(){
    const std::vector<P> sets={{0,7},{0,8},{1,2},{1,7},{1,8},{2,5},{2,6},
                              {2,7},{3,8},{4,7},{5,7},{5,8},{6,8},{7,8}};
    std::array<Z,W+1> pow10;
    pow10[0]=1;
    for(int k=1;k<=W;++k)pow10[k]=10*pow10[k-1];
    std::set<Z> total;
    U pairTotal=0,midTotal=0;
    auto before=std::chrono::steady_clock::now();
    for (P d:sets){
        std::array<std::vector<Z>,W+1> high,low;
        high[0].push_back(0); low[0].push_back(0);
        for (int k=1;k<=W;++k){
            for(const Z& p:high[k-1]) for (int x:d) {
                Z v=p*10+x;
                if(v==0)continue;
                Z b=v*90+9*d[0], c=v*90+10*d[1];
                Z b2=b*b,c2=c*c;
                if (!possible(b2/8100,c2/8100,d)) continue;
                if (possible(b2*b/729000,c2*c/729000,d)) high[k].push_back(v);
            }
            for(const Z& p:low[k-1]) for(int x:d){
                Z v=p+pow10[k-1]*x;
                Z s=v*v;
                U a=rem(s/pow10[k-1],10);
                if(a==static_cast<U>(d[0])||a==static_cast<U>(d[1]))continue;
                U b=rem(s*v/pow10[k-1],10);
                if(b!=static_cast<U>(d[0])&&b!=static_cast<U>(d[1]))low[k].push_back(v);
            }
        }
        std::array<bool,1000> allow{};
        for (int x=0;x<1000;++x){
            int a=x%10,b=x/10%10,c=x/100;
            allow[x]=a!=d[0]&&a!=d[1]&&b!=d[0]&&b!=d[1]&&c!=d[0]&&c!=d[1];
        }
        auto mid=[&](U t){ return allow[t%1000]&&allow[t/1000%1000]&&allow[t/1000000]; };
        std::array<std::vector<Ball>,W+1> data;
        std::set<Z> result;
        U pairs=0,midpass=0;
        for (int ell=2;ell<=L;++ell) {
            int k=std::max(1,ell-W);
            for (int j=k+1;j<=std::min(ell-1,W);++j)
                if (high[ell-j].size()*low[j].size()<high[ell-k].size()*low[k].size())k=j;
            auto& bs=data[k];
            if (bs.empty()) for(const Z& s:low[k]){
                Z s2=s*s;bs.push_back({s,rem(s,M),rem(s2,M),rem(s2/pow10[k],M),
                    rem((s2*s)/pow10[k],M)});
            }
            pairs+=static_cast<U>(high[ell-k].size())*bs.size();
            for(const Z& p:high[ell-k]){
                U a=rem(p*2,M),b=rem(p*3,M);
                Z block=p*pow10[k];
                for(const Ball& t:bs){
                    if(k>=9&&(!mid((t.c + a*t.x)%M)||!mid((t.d+b*t.y)%M)))continue;
                    ++midpass;
                    Z n=block+t.s, s=n*n;
                    if(!accepted(s.get_str(),d))continue;
                    Z c=s*n;
                    if(!accepted(c.get_str(),d))continue;
                    std::string w=n.get_str();
                    if(w.find(static_cast<char>('0'+d[0]))!=std::string::npos
                         &&w.find(static_cast<char>('0'+d[1]))!=std::string::npos)result.insert(n);
                }
            }
        }
        for(const Z& n:result)total.insert(n);
        pairTotal+=pairs;midTotal+=midpass;
        std::cout<<d[0]<<d[1]<<" pairs "<<pairs<<" midpass "<<midpass<<" solutions";
        for(const Z& n:result)std::cout<<" "<<n;
        std::cout<<std::endl;
    }
    std::cout<<"Digits "<<L<<"; pairs "<<pairTotal<<"; midpass "<<midTotal<<"; union";
    for(const Z& n:total)std::cout<<" "<<n;
    std::cout<<"; seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-before).count()<<std::endl;
}
