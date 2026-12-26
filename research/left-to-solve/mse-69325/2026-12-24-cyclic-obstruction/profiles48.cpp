#include <array>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
using std::array;using std::vector;
using R=array<int,8>;
static vector<R> row,types;
static vector<int> M;
static vector<int> good[1024];
static int a[5];static unsigned long long N;
constexpr R cap={5,5,5,6,6,6,6,6};
int m(const R &r){int k=0;for(int x:r)k+=x*(x-1)/2;return k;}
bool pairGood(const R&r,const R&s,int x,int y){int d=0;for(int i=0;i<8;i++)d+=r[i]*s[i];return d<=9&&(d==9||(x==4&&y==4));}
void dfs(int k,R left){
 if(k==4){
  const auto it=std::lower_bound(row.begin(),row.end(),left);
  if(it==row.end()||*it!=left)return;
  int z=it-row.begin();if(z>a[k-1])return;
  for(int t=0;t<k;t++)if(!pairGood(row[a[t]],left,M[a[t]],M[z]))return;
  a[4]=z;
  for(int j:a)for(int x:row[j])std::cout<<x<<" ";
  std::cout<<"\n";++N;return;
 }
 for(int z:good[a[k-1]]){
  bool ok=true;
  for(int i=0;i<k-1;i++)if(!pairGood(row[a[i]],row[z],M[a[i]],M[z])){ok=false;break;}
  if(!ok)continue;
  R d{};
  for(int i=0;i<8;i++){d[i]=left[i]-row[z][i];if(d[i]<0||d[i]>3*(4-k)){ok=false;break;}}
  if(ok){a[k]=z;dfs(k+1,d);}
 }
}
int main(){
 for(int j=0;j<65536;j++){
  R r{};for(int k=0;k<8;k++)r[k]=(j>>(2*(7-k)))&3;
  if(r[0]+r[1]+r[2]!=3)continue;
  if(r[3]+r[4]+r[5]+r[6]+r[7]!=6)continue;
  int k=m(r);if(k<3||k>4)continue;
  row.push_back(r);M.push_back(k);
  if(std::is_sorted(r.begin(),r.begin()+3,std::greater<int>())&&std::is_sorted(r.begin()+3,r.end(),std::greater<int>()))types.push_back(r);
 }
 std::cerr<<"raw "<<row.size()<<" types "<<types.size()<<"\n";assert(std::is_sorted(row.begin(),row.end()));
 for(int x=0;x<(int)row.size();x++)for(int y=x;y>=0;y--)if(pairGood(row[x],row[y],M[x],M[y]))good[x].push_back(y);
 for(R r:types){auto old=N;a[0]=std::lower_bound(row.begin(),row.end(),r)-row.begin();R d{};for(int k=0;k<8;k++)d[k]=cap[k]-r[k];dfs(1,d);std::cerr<<"type ";for(int x:r)std::cerr<<x;std::cerr<<" "<<(N-old)<<"\n";}
 std::cerr<<"total "<<N<<"\n";
}
