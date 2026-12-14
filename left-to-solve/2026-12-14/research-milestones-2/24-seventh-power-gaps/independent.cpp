// Direct small-field scan.  No inversions and no division by a field element.
#include <algorithm>
#include <cstdio>
#include <set>
#include <vector>
#include <cstdlib>
using namespace std;
static int power(int x,unsigned e,int p) {
    int y=1;
    for(;e;e--)y=y*x%p;
    return y;
}
static int Phi(int x,int z,int p) {
    int r=0,c[7]={7,21,35,35,21,7,1};
    for(int j=0;j<=6;j++)r=(r+c[j]*power(x,6-j,p)*power(z,j,p))%p;
    return r;
}
static int derivative(int x,int p) {
    int r=0,c[6]={42,105,140,105,42,7};
    for(int j=0;j<=5;j++)r=(r+c[j]*power(x,5-j,p))%p;
    return r;
}
int main(){
  int n=0,total=0;
  for(int p=5;p<=441;p++){
    bool pr=true;for(int i=2;i<p;i++)if(p%i==0)pr=false;
    if(!pr||p==7||p%7==1)continue;
    n++;
    int f[442],d[442],z[442];
    for(int i=0;i<p;i++){
        f[i]=Phi(i,1,p);
        if(!f[i])abort();
        d[i]=derivative(i,p);
        z[i]=Phi(i,0,p);
    }
    for(int k=1;k<p;k++){
      int k7=power(k,7,p);
      bool unit=false, affine=false, infinity=false;
      for(int i=0;i<p;i++){
        if(k*z[i]%p==7)infinity=true;
        for(int j=0;j<p;j++){
            if(k7*f[i]%p==f[j]&&(d[i]||d[j]))unit=true;
            if(i&&k*z[i]%p==f[j])affine=true;
        }
        if(unit&&affine)break;
      }
      if(!unit)abort();
      if(!affine)printf("p=%d, u=%d: %s\n",p,k,infinity?"needs extra factor":"impossible");
      bool out=(p==13&&(k==4||k==9))||(p==19&&(k==2||k==3||k==14));
      bool extra=p==13&&(k==1||k==12);
      if((!affine)!=(out||extra)||(!affine&&!infinity)!=out)abort();
      total++;
    }
  }
  printf("PASS %d primes, %d classes per test\n",n,total);
}
