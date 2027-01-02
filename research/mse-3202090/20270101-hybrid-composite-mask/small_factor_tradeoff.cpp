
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
using i64=std::int64_t;

int main(){
 constexpr int J=2944, W=GRID-J;
 const auto start=std::chrono::steady_clock::now();
 const auto ps=primes(14332);
 std::vector<uint16_t> least(W,0);
 for(const auto&p:ps)for(int i=(p.root-J%p.p+p.p)%p.p;i<W;i+=p.p)if(!least[i])least[i]=(uint16_t)p.p;
 const auto f=family(120,ps),g=family(360,ps),h=family(2520,ps); const auto F=top(f);
 constexpr int K=8;
 const std::array<int,K> limits={0,37,151,601,2503,5003,10007,14332};
 std::array<i64,K> c0{},c1{},c2{},c3{},q3{};
 std::ofstream fp("raw-survivors-all-q-after2944.tsv");
 fp<<"j\tq\te\tleastFactorOrZero\n";
 for(int i=0;i<W;++i){
  int q=25+24*(J+i),p=least[i];
  auto b=F;
  int nb=sieve_phase(f,q,b),nc=0,nd=0;
  Bits Z{};
  if(nb){auto c=lift(f,g,b);nc=sieve_phase(g,q,c);
   if(nc){Z=lift(g,h,c);nd=sieve_phase(h,q,Z);}}
  for(int k=0;k<K;++k) if(!p||p>limits[k]){
   ++c0[k];c1[k]+=nb;c2[k]+=nc;c3[k]+=nd;q3[k]+=nd!=0;
  }
  if(nd){for(int n=0;n<(int)h.E.size();++n)if(has(Z,n))fp<<J+i<<"\t"<<q<<"\t"<<h.E[n]<<"\t"<<p<<"\n";}
 }
 for(int k=0;k<K;++k) std::cout<<"FACTOR_PRELIM_MAX="<<limits[k]<<" LANES="<<c0[k]<<" D120_PAIRS="<<c1[k]
   <<" D360_PAIRS="<<c2[k]<<" D2520_LANES="<<q3[k]<<" D2520_PAIRS="<<c3[k]<<"\n";
 assert(c0[K-1]==1418179&&c3[K-1]==1023&&q3[K-1]==869);
 std::cout<<"RANGE_J="<<J<<" WIDTH="<<W<<" SECONDS="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
