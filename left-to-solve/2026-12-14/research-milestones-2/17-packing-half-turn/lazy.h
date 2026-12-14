#include <cmath>
constexpr unsigned HSHIFT=22;
struct Cache {
 static inline i64 c[S];
 static inline int reach[U+1];
 static inline unsigned key[1<<HSHIFT];
 static inline int result[1<<HSHIFT];
 static int value(int i,int j){
  if(i-j>=2*Q)return 0;
  if(i+j<=2*Q)return S;
  int l=0,h=S;
  while(h-l>1){
    int m=(l+h)/2;
    if(i128(2)*i*j*c[m]>=i128(i*i+j*j-4*Q*Q)*SCALE)l=m;
    else h=m;
  }
  return l;
 }
 static void init(){
  for(int t=0;t<S;t++){
    c[t]=lowerCos(t);if(t&&c[t]>=c[t-1])abort();
  }
  for(int i=0;i<=U;i++)reach[i]=value(U,i);
 }
 int i;
 inline int operator[](int j)const{
   if(j==U)return reach[i];
   int a=max(i,j),b=min(i,j);
   unsigned k=1+(a*32768u)+b;
   unsigned idx=(k*2654435761u)>>(32-HSHIFT);
   if(key[idx]!=k){
    key[idx]=k;result[idx]=value(a,b);
   }
   return result[idx];
 }
};
struct AngleTable {
 Cache operator[](int i)const{return Cache{i};}
}T;
