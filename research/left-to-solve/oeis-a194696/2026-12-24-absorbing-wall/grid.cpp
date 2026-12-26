#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Arc = pair<int,int>;
using Edge = array<int,4>;
const int dx[8]={1,1,0,-1,-1,-1,0,1};
const int dy[8]={0,1,1,1,0,-1,-1,-1};
struct Grid {
 int steps, W, cx,cy; int wall;
 bool corner;
 vector<uint8_t> old, candidate;
 vector<Arc> newest;
 vector<Edge> born;
 vector<pair<int,int>> active;
 Grid(int m,bool c,int wd=-1):steps(m),W(2*m+13),cx(m+6),cy(4),wall(wd),corner(c),old(W*(m+10)),candidate(old.size()){
  if(corner){
   for(int i=0;i<m+4;i++) insert(idx(i,-(i&1)),(i&1)?1:7,old);
   seed(0,0,4); seed(0,0,2);
  }else{
   seed(0,0,2); seed(0,1,6);
  }
  finish();
 }
 int idx(int x,int y) const {
  auto i=(y+cy)*W+x+cx;
  assert(x+cx>=0 && x+cx<W && y+cy>=0 && i<(int)old.size());
  return i;
 }
 int x(int i)const{return i%W-cx;} int y(int i)const{return i/W-cy;}
 int shift(int i,int d)const{return i+dy[d]*W+dx[d];}
 void insert(int i,int d,vector<uint8_t>&m){m[i]|=1u<<d;m[shift(i,d)]|=1u<<((d+4)&7);}
 Edge key(int i,int d)const{
  int j=shift(i,d);
  if(pair(x(i),y(i))>pair(x(j),y(j)))swap(i,j);
  return {x(i),y(i),x(j),y(j)};
 }
 void seed(int x0,int y0,int d){int i=idx(x0,y0);insert(i,d,old);newest.emplace_back(i,d);born.push_back(key(i,d));}
 bool cross(int i,int d,const vector<uint8_t>&m)const{
  if(!(d&1))return false;
  int p=i+dy[d]*W, e=(8-d)&7;
  return m[p]&(1u<<e);
 }
 bool allowed(int i)const{
  int X=x(i),Y=y(i);
  return ((!corner&&Y+2>=2*abs(X)) || (corner&&Y+2>=-2*X))&&(wall<0||X<=wall);
 }
 void finish(){
  sort(born.begin(),born.end()); born.erase(unique(born.begin(),born.end()),born.end());
  active.clear();
  for(auto [i,d]:newest) {int p=shift(i,d);if(has_single_bit(old[p])&&(wall<0||x(p)<wall))active.emplace_back(p,d);}
 }
 void tick(){
  vector<Arc> ready;
  for(auto [i,d]:active){
   for(int e:{(d+1)&7,(d+7)&7}){
    int j=shift(i,e);
    if(!allowed(j)||old[i]&(1u<<e)||cross(i,e,old))continue;
    insert(i,e,candidate);ready.emplace_back(i,e);
   }
  }
  newest.clear();born.clear();
  for(auto [i,d]:ready)if(!cross(i,d,candidate)){
   if(!(old[i]&(1u<<d)))born.push_back(key(i,d));
   insert(i,d,old);newest.emplace_back(i,d);
  }
  for(auto [i,d]:ready){candidate[i]=0;candidate[shift(i,d)]=0;}
  finish();
 }
};
ostream& operator<<(ostream& os,const Edge& e){return os<<e[0]<<","<<e[1]<<","<<e[2]<<","<<e[3];}
int main(int argc,char**argv){
 int M=argc>1?stoi(argv[1]):4096;
 if(argc>2 && string(argv[2])=="corner"){
  Grid c(M,true);
  for(int n=1;n<=M;n++){
    cout<<n<<" "<<c.born.size()<<" "<<c.active.size();
    for(auto[e,d]:c.active)cout<<" "<<c.x(e)<<","<<c.y(e)<<","<<dx[d]<<","<<dy[d];
    cout<<"\n";
    if(n<M)c.tick();
  }
  return 0;
 }
 Grid w(M+1,false), corner(M/2+3,true);
 vector<int> C={0};
 for(int n=1;n<=M/2+2;n++){C.push_back(corner.born.size());corner.tick();}
 long long matched=0,total=0,reflectedJoins=0;
 uint64_t digest=0xCBF29CE484222325ull;
 int T=0;
 for(int n=1;n<=M+1;n++){
  total+=w.born.size();
  if(n==T+1 && T>=4){
   int h=T/2;
   assert(w.born.size()==4);
   Grid fold(T+1,true,h);
   // The original wide wedge above the finished top zigzag is compared
   // with the fresh clipped corner, without referring to the literal solver.
   int lastBelow=0;
   for(int r=1;r<=min(T,M+1-T);r++){
    vector<Edge> proj;
    for(auto e:w.born){
     for(int v:e) digest=(digest^uint32_t(v))*1099511628211ull;
     if(e[2]<=0 && !(e[0]==0&&e[2]==0))
      proj.push_back({e[0]+h,e[1]-T,e[2]+h,e[3]-T});
     if(e[0]==0||e[2]==0)++reflectedJoins;
    }
    assert(proj==fold.born);
    assert(proj.size()*2==w.born.size());
    if(r<=h+1)assert(w.born.size()==2u*C[r]);
    if(T>=16&&r==h+2)assert(w.born.size()+8==2u*C[r]);
    if(T>=16&&r==h+3)assert(w.born.size()+12==2u*C[r]);
    if(r>=h+1){
     for(auto [z,dir]:fold.active)if(fold.y(z)<h)lastBelow=r-h;
    }
    matched+=proj.size();
    if(r==T){
     assert(w.born.size()==2u*T && w.active.size()==2u);
     int countLow=0;
     for(auto [i,d]:w.active){if(w.y(i)==n)++countLow;}
     assert(countLow==2);
     // Diagnostic only: no claimed pattern for low active tips.
     cout<<"T "<<T<<" strip stages "<<r<<" last below "<<lastBelow<<" terminal "<<w.born.size()<<"\n";
    }
    if(r<min(T,M+1-T)){
     w.tick();fold.tick();n++;total+=w.born.size();
    }
   }
   T=2*T;
  } else if((n&(n-1))==0)T=n;
  if(n!=M+1)w.tick();
 }
 cout<<"half births "<<matched<<" visited "<<total<<" wall incidence "<<reflectedJoins<<" digest "<<hex<<digest<<dec<<"\n";
}
