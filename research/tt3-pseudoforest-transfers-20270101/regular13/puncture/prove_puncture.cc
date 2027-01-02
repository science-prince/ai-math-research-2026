/* Pilot: cover every way of reattaching any root x to a semi-regular puncture.
   A full regular cover gives only 19 exceptional spoke masks per root. */
#define main regular_driver
#include "../pack_regular13.cc"
#undef main
#include <array>
#include <bit>
#include <map>
#include <vector>

using Mask=__uint128_t;
constexpr Mask All=(Mask(1)<<M)-1;
struct HexTri{Mask s,d,e;};
std::array<HexTri,NT> F;
void setup(){
 init();
 for(int i=0;i<NT;i++){
   auto [a,b,c]=edges[i];Mask x=Mask(1)<<a,y=Mask(1)<<b,z=Mask(1)<<c;
   F[i]={x|y|z,x|z,y};
 }
}
Mask parse(const std::string& s){
 Mask m=0;for(int i=0;i<M;i++)if(s[i]=='1')m|=Mask(1)<<i;return m;
}
bool ok(Mask m,int t){
 auto z=F[t];Mask v=z.s&m;return v!=z.d&&v!=z.e;
}
bool arcM(Mask m,int a,int b){return bool(m>>eid[a][b]&1)==(a<b);}
Mask attach(Mask m,int x,unsigned spokes){
 for(int y=0;y<N;y++)if(y!=x){
   Mask e=Mask(1)<<eid[x][y];
   bool a=(spokes>>y)&1u;
   if(a==(x<y))m|=e;else m&=~e;
 }
 return m;
}
struct Pair{unsigned bad,u,v;};
struct PerRoot {
 std::array<Pair,6> p;
 int sz=0;
 unsigned free=0,cyc=0;
};
PerRoot rootPairs(Mask m,const std::vector<int>& A,int x){
 PerRoot E;E.free=((1u<<N)-1)^(1u<<x);
 for(int j:A){
   auto t=vertices[j];if(t[0]!=x&&t[1]!=x&&t[2]!=x)continue;
   int y=t[t[0]==x?1:0],z=t[t[2]==x?1:2];
   assert(y!=x&&z!=x&&y!=z);
   unsigned a=1u<<y,b=1u<<z,c=arcM(m,y,z)?a:b;
   E.p[E.sz++]={c,a,b};E.free^=a|b;E.cyc|=c;
 }
 return E;
}
int lost(const PerRoot&E,unsigned v){
 int n=0;for(int i=0;i<E.sz;i++)n+=((v&(E.p[i].u|E.p[i].v))==E.p[i].bad);return n;
}
std::vector<int> bads(const PerRoot&E,int threshold){
 if(E.sz<threshold)return {};
 if(E.sz==6&&threshold==5){
   std::vector<int> Q;Q.reserve(19);Q.push_back(E.cyc);
   for(int j=0;j<6;j++){Q.push_back(E.cyc^E.p[j].u);Q.push_back(E.cyc^E.p[j].v);Q.push_back(E.cyc^(E.p[j].u|E.p[j].v));}
   return Q;
 }
 std::vector<int> z;
 auto rec=[&](auto&& self,int i,int missing,unsigned v)->void{
   if(missing>E.sz-i)return;
   if(i==E.sz){
     if(missing<=0)for(unsigned t=E.free;;t=(t-1)&E.free){
       z.push_back(v|t);if(!t)break;
     }
     return;
   }
   for(unsigned t:{0u,E.p[i].u,E.p[i].v,E.p[i].u|E.p[i].v})
     self(self,i+1,missing-(t==E.p[i].bad),v|t);
 };
 rec(rec,0,threshold,0);
 return z;
}
std::vector<int> avail(Mask m,Mask left){
 std::vector<int>A;for(int j=0;j<NT;j++)if((F[j].s&left)==F[j].s&&ok(m,j))A.push_back(j);
 return A;
}
bool extend(const std::vector<int>& A,int n,Mask used,std::vector<int>& P,unsigned i=0){
 if(!n)return true;
 for(;i<A.size();i++)if(!(used&F[A[i]].s)){
   P.push_back(A[i]);if(extend(A,n-1,used|F[A[i]].s,P,i+1))return true;P.pop_back();
 }
 return false;
}
std::vector<int> local(Mask m,const std::vector<int>& P0){
 if(P0.empty())return {};
 std::vector<int>P;Mask left=All;
 for(int j:P0)if(ok(m,j)){P.push_back(j);left^=F[j].s;}
 if(P.size()>=22){P.resize(22);return P;}
 int need=22-P.size(),k=P.size();
 if(extend(avail(m,left),need,0,P))return P;
 for(int i=0;i<k;i++){
   auto Q=P;Q.erase(Q.begin()+i);
   if(extend(avail(m,left|F[P[i]].s),need+1,0,Q))return Q;
 }
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
   auto Q=P;Q.erase(Q.begin()+j);Q.erase(Q.begin()+i);
   if(extend(avail(m,left|F[P[i]].s|F[P[j]].s),need+2,0,Q))return Q;
 }
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){
   auto Q=P;Q.erase(Q.begin()+l);Q.erase(Q.begin()+j);Q.erase(Q.begin()+i);
   if(extend(avail(m,left|F[P[i]].s|F[P[j]].s|F[P[l]].s),need+3,0,Q))return Q;
 }
 return {};
}
void auditGood(Mask m,const std::vector<int>& P){
 Mask s=0;
 for(int j:P){assert(j>=0&&j<NT&&ok(m,j)&&!(s&F[j].s));s|=F[j].s;}
}
// Deterministic PRNG in shared DLX row-order override, no approximate search acceptance.
void dump(const std::vector<int>& P,std::ofstream& w){
 unsigned char z[54]={};
 z[0]=P.size();for(unsigned j=0;j<P.size();j++){z[2+2*j]=P[j]&255;z[3+2*j]=P[j]>>8;}
 w.write(reinterpret_cast<const char*>(z),sizeof(z));
}
void little(std::ostream& w,unsigned n,int bytes){
 for(int j=0;j<bytes;j++)w.put(char((n>>(8*j))&255));
}
struct Patch{unsigned x,spokes,alt,keep;std::vector<int> add;};
Patch codePatch(unsigned x,unsigned spokes,bool alt,const std::vector<int>& P,const std::vector<int>& Q){
 Patch r{x,spokes,unsigned(alt),0,{}};
 for(auto z:Q){
    auto it=std::find(P.begin(),P.end(),z);
    if(it==P.end())r.add.push_back(z);
    else r.keep|=1u<<(it-P.begin());
 }
 assert(std::popcount(r.keep)+r.add.size()==22);
 return r;
}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 U lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);
 assert(lo<hi);
 std::ifstream src(argv[3],std::ios::binary);std::ofstream out(argv[4],std::ios::binary), patch(argv[5],std::ios::binary);
 assert(src.good()&&out.good()&&patch.good());src.seekg(lo*54);
 setup();U i=0,fail=0,done=0,nodes=0,bad0=0,bad1=0,repaired=0,alternate=0;
 std::string s;DL d;
 while(i<hi&&std::cin>>s){
   U id=i++;if(id<lo)continue;
   unsigned char r[54];assert(src.read(reinterpret_cast<char*>(r),54));
   int n=r[0]==1?26:r[0]==4?24:25;
   assert(r[0]>=1&&r[0]<=4);
   std::vector<int>A;
   for(int x=0;x<n;x++)A.push_back(r[2+2*x]+256*r[3+2*x]);
   Mask m=parse(s);auditGood(m,A);
   load(s);
   std::vector<int>Z;
   if(n==26){
     for(unsigned k=1;k<=2;k++){
       if(d.solve(-1,9000,0x257af1aau^(unsigned)id^(k*0x9e3779b9u))){
         Z.assign(d.chosen,d.chosen+d.depth);auditGood(m,Z);break;
       }
     }
     nodes+=d.nodes;
   }
   alternate+=!Z.empty();dump(Z,out);
   std::vector<Patch> patchRow;
   for(int x=0;x<N;x++){
     auto e=rootPairs(m,A,x);
     auto f=rootPairs(m,Z,x);
     if(n==26&&!Z.empty()&&std::popcount(e.cyc^f.cyc)>4){
       assert(e.sz==6&&f.sz==6);bad0+=19;continue;
     }
     for(int v:bads(e,n-21)){
       bad0++;
       assert(lost(e,v)>=n-21);
       if(!Z.empty()&&int(Z.size())-lost(f,v)>=22)continue;
       auto u=attach(m,x,v);bad1++;
       auto ans=local(u,A);bool alt=false;if(ans.empty()){ans=local(u,Z);alt=true;}
       if(ans.empty()){
         fail++;std::cout<<"FAIL "<<id<<" "<<x<<" "<<v<<"\\n";continue;
       }
       assert(ans.size()==22);auditGood(u,ans);repaired++;
       patchRow.push_back(codePatch(x,v,alt,alt?Z:A,ans));
     }
   }
   assert(patchRow.size()<65536);
   little(patch,patchRow.size(),2);
   for(const auto& g:patchRow){
     little(patch,g.x,1);little(patch,g.spokes,2);little(patch,g.alt,1);
     little(patch,g.keep,4);little(patch,g.add.size(),1);
     for(int j:g.add)little(patch,j,2);
   }
   done++;
   if(done%10000==0)std::cout<<"progress "<<id+1<<" "<<alternate<<" "<<bad0<<" "<<bad1<<" "<<repaired<<" "<<fail<<std::endl;
 }
 assert(out.good()&&patch.good()&&i==hi);
 std::cout<<"FINAL "<<lo<<" "<<hi<<" rows "<<done<<" alternate "<<alternate<<" baseline-fail "
   <<bad0<<" extra-fail "<<bad1<<" repaired "<<repaired<<" unresolved "<<fail<<" last-nodes "<<nodes<<std::endl;
 return fail?4:0;
}
