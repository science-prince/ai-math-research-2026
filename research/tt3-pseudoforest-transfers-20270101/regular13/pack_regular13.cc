/* Exact TT3 covers on a bounded stripe of Brendan McKay's regular13 list.
   Missing cases are always listed (CAP is not an impossibility proof). */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
using A=std::array<int,3>;
using U=uint64_t;
constexpr int N=13, M=78, NT=286, NDL=1+M+3*NT;
int x[M],y[M],eid[N][N];A vertices[NT],edges[NT];
unsigned char pack[2+52];
void init(){
  for(int a=0,i=0;a<N;a++)for(int b=a+1;b<N;b++,i++){
    eid[a][b]=eid[b][a]=i;x[i]=a;y[i]=b;
  }
  for(int a=0,i=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++,i++){
    vertices[i]={a,b,c};edges[i]={eid[a][b],eid[a][c],eid[b][c]};
  }
}
bool arc[N][N],tt[NT];
void load(const std::string& p){
  assert(p.size()==M);int dg[N]={};int eligible=0;
  for(int k=0;k<M;k++){
    int a=x[k],b=y[k];assert(p[k]=='0'||p[k]=='1');
    bool z=p[k]=='1';arc[a][b]=z;arc[b][a]=!z;dg[z?a:b]++;
  }
  for(int a=0;a<N;a++)assert(dg[a]==6);
  for(int j=0;j<NT;j++){
    auto [a,b,c]=vertices[j];
    eligible+=tt[j]=!(arc[a][b]==arc[b][c]&&arc[b][c]==arc[c][a]);
  }
  assert(eligible==195);
}
bool car(){
  // Regular + local transitivity characterizes the carousel.
  for(int j=0;j<NT;j++)if(!tt[j]){
    auto [a,b,c]=vertices[j];
    for(int v=0;v<N;v++)if(v!=a&&v!=b&&v!=c&&arc[v][a]==arc[v][b]&&arc[v][b]==arc[v][c])return false;
  }
  return true;
}
struct DL {
  int L[NDL],R[NDL],Uu[NDL],D[NDL],C[NDL],S[NDL],row[NDL];
  int chosen[26],depth,used,nc; U nodes,cap;bool capped;
  void reset(int n,U budget){
    nc=n;used=n+1;nodes=0;cap=budget;depth=0;capped=false;
    for(int c=0;c<=n;c++){L[c]=c?c-1:n;R[c]=c<n?c+1:0;Uu[c]=D[c]=c;C[c]=c;S[c]=0;}
  }
  void add(A col,int t){
    int base=used;used+=3;
    for(int i=0;i<3;i++){
      int p=base+i,c=col[i],top=Uu[c];
      L[p]=base+(i+2)%3;R[p]=base+(i+1)%3;C[p]=c;row[p]=t;
      D[p]=c;Uu[p]=top;D[top]=p;Uu[c]=p;++S[c];
    }
  }
  void cover(int c){
    L[R[c]]=L[c];R[L[c]]=R[c];
    for(int a=D[c];a!=c;a=D[a])for(int b=R[a];b!=a;b=R[b]){
      D[Uu[b]]=D[b];Uu[D[b]]=Uu[b];--S[C[b]];
    }
  }
  void restore(int c){
    for(int a=Uu[c];a!=c;a=Uu[a])for(int b=L[a];b!=a;b=L[b]){
      ++S[C[b]];D[Uu[b]]=b;Uu[D[b]]=b;
    }
    L[R[c]]=c;R[L[c]]=c;
  }
  bool search(){
    if(++nodes>cap){capped=true;return false;}
    if(!R[0])return true;
    int c=R[0];for(int d=R[c];d;d=R[d])if(S[d]<S[c])c=d;
    if(!S[c])return false;
    cover(c);
    for(int a=D[c];a!=c;a=D[a]){
      chosen[depth++]=row[a];for(int b=R[a];b!=a;b=R[b])cover(C[b]);
      if(search())return true;
      for(int b=L[a];b!=a;b=L[b])restore(C[b]);
      --depth;if(capped)break;
    }
    restore(c);return false;
  }
  bool solve(int leave,U cap,unsigned seed=0){
    int cols[M],n=0;bool omit[M]={};
    if(leave>=0)for(int e:edges[leave])omit[e]=true;
    for(int i=0;i<M;i++)cols[i]=omit[i]?0:++n;
    reset(n,cap);
    if(seed){
      int pos[NT];for(int j=0;j<NT;j++)pos[j]=j;
      for(int j=NT-1;j>0;j--){
        seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
        std::swap(pos[j],pos[seed%(j+1)]);
      }
      for(int j:pos)if(tt[j]){
        auto [a,b,c]=edges[j]; if(cols[a]&&cols[b]&&cols[c])add({cols[a],cols[b],cols[c]},j);
      }
    }else{
      for(int j=0;j<NT;j++)if(tt[j]){
        auto [a,b,c]=edges[j]; if(cols[a]&&cols[b]&&cols[c])add({cols[a],cols[b],cols[c]},j);
      }
    }
    return search();
  }
  void write(std::ostream& out,int status,int leave){
    // status 0=no witness, 1=full, 2=analytic carousel one-triangle leave,
    // 3=full attempt capped/empty with a one-triangle-leave witness.
    pack[0]=static_cast<unsigned char>(status);pack[1]=0;
    assert((status==0&&depth==0)||(status==1&&depth==26)||(status>=2&&depth==25));
    bool seen[M]={};
    if(leave>=0){
      for(int e:edges[leave])seen[e]=true;
    }
    for(int i=0;i<26;i++){
      int q=i<depth?chosen[i]:(i==25&&leave>=0?leave:0);
      pack[2+2*i]=q&255;pack[3+2*i]=q>>8;
      if(i<depth){
        assert(tt[q]);for(int e:edges[q]){assert(!seen[e]);seen[e]=true;}
      }
    }
    if(status)for(bool v:seen)assert(v);
    out.write(reinterpret_cast<const char*>(pack),sizeof(pack));
  }
};
int main(int argc,char**argv){
  if(argc!=5)return 2;
  U lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10),
    cap=std::strtoull(argv[3],nullptr,10);
  assert(lo<hi&&cap>100);
  std::ofstream w(argv[4],std::ios::binary);assert(w.good());
  init();DL exact;U row=0,full=0,carousel=0,cap25=0,miss25=0,incomplete=0,nodes=0,peak=0,again=0;
  std::string p;
  while(row<hi&&std::cin>>p){
    U i=row++;if(i<lo)continue;
    load(p);const bool ca=car();
    int status=0,lv=-1;bool empty=false;U here=0;
    if(!ca){
      if(exact.solve(-1,cap))status=1;
      else{
        empty=!exact.capped;
        if(!empty)for(unsigned trial=1;trial<=2;trial++){
          again++;
          if(exact.solve(-1,cap,0x35a46b93u^(unsigned)i^(trial*0x9e3779b9u))){status=1;break;}
          if(!exact.capped){empty=true;break;}
        }
      }
      here=exact.nodes;
    }
    if(!status){
      for(int j=0;j<NT;j++)if(!tt[j]){
        bool yes=exact.solve(j,cap);here+=exact.nodes;
        if(yes){status=ca?2:3;lv=j;break;}
      }
    }
    peak=std::max(peak,here);nodes+=here;
    if(status==1)full++;
    else if(status==2)carousel++;
    else if(status==3){
      if(empty)miss25++;else cap25++;
      std::cout<<(empty?"MISS25 ":"CAP25 ")<<i<<" "<<lv<<" "<<p<<std::endl;
    }else{incomplete++;std::cout<<"NO25 "<<i<<" "<<p<<std::endl;}
    exact.write(w,status,lv);
    if(row%10000==0)std::cout<<"progress "<<row<<" "<<full<<" "<<carousel<<" "<<cap25<<" "<<miss25<<" "<<incomplete<<" "<<nodes<<" "<<again<<std::endl;
  }
  assert(w.good());
  if(row!=hi)return 3;
  std::cout<<"final "<<lo<<" "<<hi<<" full "<<full<<" carousel "<<carousel<<" capped25 "
    <<cap25<<" missed25 "<<miss25<<" no25 "<<incomplete<<" measured_nodes "<<nodes
    <<" peak_measured_nodes "<<peak<<" alternate_attempts "<<again<<"\n";
  return incomplete?4:0;
}
