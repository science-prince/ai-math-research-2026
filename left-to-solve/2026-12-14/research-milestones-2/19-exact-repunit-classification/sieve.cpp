#include <bits/stdc++.h>
using namespace std;
const int lim=3407,K=1000000;
bool P(int n){ for (int i=2;i*i<=n;i++) if(n%i==0)return false;return n>=2; }
long long pw(int a,int n,long long m){
 long long x=a,r=1;
 while(n){if(n&1)r=(__int128)r*x%m;n/=2; x=(__int128)x*x%m;}
 return r;
}
int main(){
 int n=0, f=0;
 for(int k=23;k<lim;k++){
  if(!P(k))continue;
  ++n;
  bool found=false;
  for(long long j=1;j<=K;j++){
   long long q=2*j*k+1;
   if(q%5!=1&&q%5!=4)continue;
   if((q%3)==0||(q%7)==0||(q%11)==0||(q%13)==0||(q%17)==0||(q%19)==0||(q%23)==0||(q%29)==0)continue;
   if(pw(5,k,q)==1){cout<<k<<" "<<q<<"\n"; found=true;break;}
  }
  if(found)f++;
 }
 cerr<<"tested "<<n<<" found "<<f<<" missing "<<n-f<<endl;
}
