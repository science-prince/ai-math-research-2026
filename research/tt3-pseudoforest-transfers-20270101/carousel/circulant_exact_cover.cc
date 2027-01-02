/* Output literal TT3 exact-cover witnesses for all noncarousel multiplier
   reps and each cyclic leave shape of the carousel. A cap is never a proof. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint64_t;
using Triple=std::array<int,3>;
U rng=0x89c060d21fc5de77ULL;
U mix(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
struct Dlx{
  std::vector<int> L,R,Uu,D,C,S,T,chosen; U visits=0,budget;int root=0;
  bool cap=false;
  Dlx(int n,U budget):budget(budget){
    for(int i=0;i<=n;i++){
      L.push_back(i?i-1:n);R.push_back(i<n?i+1:0);Uu.push_back(i);D.push_back(i);
      C.push_back(i);S.push_back(0);T.push_back(-1);
    }
  }
  void add(Triple row,int tag){
    int first=L.size();
    for(int i=0;i<3;i++){
      int c=row[i],x=L.size(),up=Uu[c];assert(c>0);
      L.push_back(first+(i+2)%3);R.push_back(first+(i+1)%3);
      Uu.push_back(up);D.push_back(c);C.push_back(c);S.push_back(0);T.push_back(tag);
      D[up]=x;Uu[c]=x;S[c]++;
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
    if(++visits>budget){cap=true;return false;}
    if(R[root]==root)return true;
    int c=R[root];for(int b=R[c];b!=root;b=R[b])if(S[b]<S[c])c=b;
    if(!S[c])return false;
    cover(c);
    for(int a=D[c];a!=c;a=D[a]){
      chosen.push_back(T[a]);for(int b=R[a];b!=a;b=R[b])cover(C[b]);
      if(search())return true;
      for(int b=L[a];b!=a;b=L[b])restore(C[b]);
      chosen.pop_back();if(cap)break;
    }
    restore(c);return false;
  }
};
bool maskArc(int n, int z, int a, int b){
  int d=(b+n-a)%n,h=(n-1)/2;assert(d>0);
  return d<=h ? (z>>(d-1))&1 : !((z>>(n-d-1))&1);
}
bool tt(int n,int mask,Triple t){
  auto a=t[0],b=t[1],c=t[2];return !(maskArc(n,mask,a,b)==maskArc(n,mask,b,c)
                                     &&maskArc(n,mask,b,c)==maskArc(n,mask,c,a));
}
int scaled(int n,int mask,int u){
  int h=(n-1)/2,res=0;
  for(int d=1;d<=h;d++){int a=((mask>>(d-1))&1)?d:n-d;int b=(a*u)%n;if(b<=h)res|=1<<(b-1);}
  return res;
}
void solve(int n,int mask,Triple lv,U cap,int maxtries){
  int id[64][64]={},m=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
    if((a==lv[0]&&(b==lv[1]||b==lv[2]))||(a==lv[1]&&b==lv[2]))continue;
    id[a][b]=++m;
  }
  std::vector<Triple> triples,rows;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
    if(id[a][b]&&id[a][c]&&id[b][c]&&tt(n,mask,{a,b,c})){
      triples.push_back({a,b,c});rows.push_back({id[a][b],id[a][c],id[b][c]});
    }
  }
  U total=0;
  for(int trial=0;trial<maxtries;trial++){
    Dlx d(m,cap);std::vector<int> perm(rows.size());for(int i=0;i<(int)perm.size();i++)perm[i]=i;
    if(trial>0)for(int i=perm.size()-1;i>0;--i)std::swap(perm[i],perm[mix()%(i+1)]);
    for(int i:perm)d.add(rows[i],i);
    bool ok=d.search();total+=d.visits;
    if(ok){
      std::cout<<"OK "<<n<<" "<<mask;for(int x:lv)std::cout<<" "<<x;
      std::cout<<" "<<triples.size()<<" "<<total<<" "<<d.chosen.size();
      assert(d.chosen.size()*3==unsigned(m));for(int i:d.chosen)for(int j:triples[i])std::cout<<" "<<j;
      std::cout<<std::endl;return;
    }
    if(!d.cap){
      std::cout<<"MISS "<<n<<" "<<mask;for(int x:lv)std::cout<<" "<<x;
      std::cout<<" "<<total<<std::endl;return;
    }
  }
  std::cout<<"CAP "<<n<<" "<<mask;for(int x:lv)std::cout<<" "<<x;
  std::cout<<" "<<total<<std::endl;
}
int main(int argc,char**argv){
  if(argc!=4)return 2;
  int n=std::atoi(argv[1]),tries=std::atoi(argv[3]);U cap=std::strtoull(argv[2],nullptr,10);
  assert(n>=7&&n<=37&&n%6==1&&cap>0&&tries>0);
  for(int i=2;i*i<=n;i++)assert(n%i);
  int h=(n-1)/2;std::vector<bool> seen(1<<h);
  for(int z=0;z<(1<<h);z++)if(!seen[z]){
    std::set<int> orbit;for(int u=1;u<n;u++)orbit.insert(scaled(n,z,u));
    for(int a:orbit)seen[a]=true;
    std::cout<<"ORBIT "<<n<<" "<<z<<" "<<orbit.size()<<std::endl;
    if(z || !((h*(h+1)/2)&1))solve(n,z,{-1,-1,-1},cap,tries);
  }
  if(n==7){solve(7,3,{0,1,3},cap,tries);solve(7,3,{0,1,5},cap,tries);}
  if((h*(h+1)/2)&1)for(int a=1;a<=h;a++)for(int b=a;b<=h;b++){
    int c=n-a-b;if(c<b||c>h)continue;Triple t={0,a,a+b};assert(!tt(n,0,t));
    solve(n,0,t,cap,tries);
  }
}
