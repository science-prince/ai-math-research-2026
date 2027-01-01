
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using U=std::uint64_t;
constexpr int MAX_WORDS=14;
constexpr int GRID=8557458;
using Bits=std::array<U,MAX_WORDS>;
struct PrimeEntry {int p,root; std::vector<int> divs;};
struct Table { int p; int values; std::vector<U> a; std::int64_t failed; };
struct Family {int D, W; std::vector<int> E,ix; std::vector<Table> tables;};
int modpow(int a,int n,int p){
    int x=1;
    for (;n;a=int(1LL*a*a%p),n>>=1) if(n&1) x=int(1LL*x*a%p);
    return x;
}
std::vector<PrimeEntry> primes(int mx) {
    std::vector<bool> isp(mx+1,true); isp[0]=isp[1]=false;
    for(int i=2;i*i<=mx;i++) if(isp[i])for(int j=i*i;j<=mx;j+=i)isp[j]=false;
    std::vector<PrimeEntry> out;
    for(int p=5;p<=mx;p++) if(isp[p]) {
        std::vector<int> fac;
        for(int x=p-1,d=2;d<=x;d++) if(x%d==0){fac.push_back(d); do{x/=d;}while(x%d==0);}
        int r=0; while((25+24*r)%p) ++r; assert(r<p);
        out.push_back({p,r,fac});
    }
    return out;
}
Bits top(const Family& F) {
    Bits b{};
    for(int i=0;i<(int)F.E.size();++i) b[i/64]|=U(1)<<(i%64);
    return b;
}
bool has(const Bits& b,int i){return i>=0 && ((b[i/64]>>(i%64))&1);}
void mark(Bits& b,int i){b[i/64]|=U(1)<<(i%64);}
Bits lift(const Family& F,const Family& G,const Bits& b){
    assert(G.D%F.D==0); Bits x{};
    for(int i=0;i<(int)G.E.size();++i)
        if(has(b,F.ix[G.E[i]%F.D])) mark(x,i);
    return x;
}
int pop(const Bits& b,int W){int x=0;for(int i=0;i<W;i++)x+=__builtin_popcountll(b[i]);return x;}
Family family(int D,const std::vector<PrimeEntry>& pp){
    Family f{D,0,{},std::vector<int>(D,-1),{}};
    for(int e=0;e<D;e++) if(e%6==2||e%6==4){f.ix[e]=(int)f.E.size();f.E.push_back(e);}
    f.W=((int)f.E.size()+63)/64;
    assert(f.W<=MAX_WORDS);
    const Bits full=top(f);
    for(const auto& z:pp){
        const int p=z.p;if(p>5000)break;
        std::vector<unsigned char> image(p,0);
        for(int r=0;r<p;r++) image[(1LL*r*r%p*r+p-r)%p]=1;
        Table t{p,(int)f.E.size(),std::vector<U>(p*f.W),0};
        std::vector<char> good(D);
        for(int q=0;q<p;q++){
            int o=p-1;
            if(q)for(int d:z.divs)while(o%d==0&&modpow(q,o/d,p)==1)o/=d;
            const int df=std::gcd(D,o),h=o/df;
            if(!q||h>3){
                std::copy_n(full.begin(),f.W,t.a.begin()+q*f.W);
                continue;
            }
            int step=modpow(q,df,p),val=1;
            for(int r=0;r<df;r++){
                bool ok=false;
                for(int s=0,v=val;s<h;++s,v=int(1LL*v*step%p)) if(image[(v+p-q)%p]){
                    ok=true;break;
                }
                good[r]=ok;
                val=int(1LL*val*q%p);
            }
            for(int i=0;i<(int)f.E.size();++i){
                if(good[f.E[i]%df]) t.a[q*f.W+i/64]|=U(1)<<(i%64);
                else ++t.failed;
            }
        }
        if(t.failed)f.tables.push_back(std::move(t));
    }
    std::sort(f.tables.begin(),f.tables.end(),[](const Table&a,const Table&b){
        auto x=a.failed*b.p,y=b.failed*a.p;
        return x==y?a.p<b.p:x>y;
    });
    return f;
}
int sieve_phase(const Family& f,int q,Bits& b){
    if(!pop(b,f.W)) return 0;
    for(const auto&t:f.tables){
        int pos=(q%t.p)*f.W;
        U a=0;
        for(int i=0;i<f.W;i++){b[i]&=t.a[pos+i];a|=b[i];}
        if(!a)return 0;
    }
    return pop(b,f.W);
}
int main(int argc,char**argv){
    assert(argc==4);
    const int J=std::stoi(argv[1]),w=std::stoi(argv[2]);
    assert(J>=1920&&w>0&&J+w<=GRID);
    const auto start=std::chrono::steady_clock::now();
    auto elapsed=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    const auto pp=primes(14332);
    std::vector<bool> composite(w,false);
    for(const auto& z:pp){
        const int p=z.p;if(1LL*p*p>25+24*(J+w-1))break;
        assert(p<25+24*J);
        for(int j=(z.root-J%p+p)%p;j<w;j+=p)composite[j]=true;
    }
    Family f=family(120,pp),g=family(360,pp),h=family(2520,pp);
    std::cout<<"RANGE_J="<<J<<" WIDTH="<<w<<" CACHED_MODS "<<f.tables.size()<<" "<<g.tables.size()<<" "<<h.tables.size()
             <<" INIT_SECONDS="<<elapsed()<<std::endl;
    std::ofstream residual(argv[3]); assert(residual);
    residual<<"j\tq\tphase2520\n";
    long long n=0,c1=0,c2=0,c3=0,p1=0,p2=0,p3=0;
    const Bits F=top(f);
    for(int j=0;j<w;j++){
        if(composite[j])continue;
        ++n;
        const int q=25+24*(J+j);
        Bits b=F;
        int nb=sieve_phase(f,q,b); if(!nb)continue;
        ++c1; p1+=nb;
        Bits c=lift(f,g,b);
        int nc=sieve_phase(g,q,c); if(!nc)continue;
        ++c2; p2+=nc;
        Bits d=lift(g,h,c);
        int nd=sieve_phase(h,q,d); if(!nd)continue;
        ++c3; p3+=nd;
        for(int i=0;i<(int)h.E.size();++i) if(has(d,i))residual<<(J+j)<<"\t"<<q<<"\t"<<h.E[i]<<"\n";
    }
    std::cout<<"PRIME="<<n<<" COMPOSITE="<<(w-n)
             <<" D120_LANES="<<c1<<" D120_PHASES="<<p1
             <<" D360_LANES="<<c2<<" D360_PHASES="<<p2
             <<" D2520_LANES="<<c3<<" D2520_PHASES="<<p3
             <<" TOTAL_SECONDS="<<elapsed()<<std::endl;
}
