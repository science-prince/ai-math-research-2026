#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <cassert>
#include <algorithm>
using U=uint64_t;
int main(){
 std::ifstream f("SquareGridMatrix55.txt");U a[55]{};int edges=0;std::string s;
 for(int i=0;i<55;i++){f>>s;assert(s.size()==55);for(int j=0;j<55;j++)if(s[j]=='1'){a[i]|=U(1)<<j;edges++;}else assert(s[j]=='.');}
 unsigned long long nrows=0,maxboxes=0;int high=-1;
 auto choose=[](int n,int k)->unsigned long long {if(k<0||k>n)return 0;unsigned long long r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;return r;};
 for(int i=0;i<51;i++)for(int j=i+1;j<52;j++)for(int k=j+1;k<53;k++)for(int l=k+1;l<54;l++)for(int m=l+1;m<55;m++){
 U c[6]{}; c[0]=(U(1)<<55)-1;
 for(int v:{i,j,k,l,m})for(int t=5;t>=1;t--)c[t]|=c[t-1]&a[v];
 nrows++;int merit=0;for(int t=1;t<=5;t++)merit+=std::min(5,std::popcount(c[t]));
 if(merit<high)continue;if(merit>high){high=merit;maxboxes=0;}
 int left=5;unsigned long long ways=1;for(int t=5;t>=0;t--){int avail=std::popcount(c[t])-(t==5?0:std::popcount(c[t+1]));int take=std::min(left,avail);ways*=choose(avail,take);left-=take;}assert(left==0);maxboxes+=ways;
 }
 std::cout<<"edges "<<edges<<" row subsets "<<nrows<<" maximum edges "<<high<<" maximizing boxes "<<maxboxes<<"\n";assert(edges==346&&high==22&&maxboxes==417);
}
