// All quantities here are integers. SCALE=10^16. Angles in millionths of pi.
using i64 = long long;
using i128 = __int128_t;
constexpr i64 SCALE=10000000000000000LL;
static i64 lowerCos(int t){
 // pi < 3.1415926536; x=3.1415926536*t/10^6, x*SCALE is exact.
 i64 x=31415926536LL*t;
 i64 xLo=(i128(x)*x)/SCALE;
 i64 xHi=(i128(x)*x+SCALE-1)/SCALE;
 i64 a=SCALE,b=SCALE,c=SCALE;
 for(int k=1;k<=11;k++){
  i64 den=SCALE*(2*k-1)*(2*k);
  a=i128(a)*xLo/den;
  b=(i128(b)*xHi+den-1)/den;
  c+=(k&1)?-b:a;
 }
 return c;
}
static void angles(){
 static i64 c[S];
 for(int t=0;t<S;t++){
  c[t]=lowerCos(t);
  if(t && c[t]>=c[t-1])abort();
 }
 for(int i=0;i<=U;i++)for(int j=0;j<=i;j++){
  int z=0;
  if(i-j>=2*Q)z=0;
  else if(i+j<=2*Q)z=S;
  else{
   int l=0,h=S;
   while(h-l>1){
    int m=(l+h)/2;
    if(i128(2)*i*j*c[m]>=i128(i*i+j*j-4*Q*Q)*SCALE)l=m;
    else h=m;
   }
   z=l;
  }
  T[i][j]=T[j][i]=z;
 }
}
