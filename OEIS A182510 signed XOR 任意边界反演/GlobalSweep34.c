
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <time.h>
typedef __uint128_t Word;
int main(int argc,char **argv) {
  if(argc!=3)return 2;
  unsigned w0=(unsigned)strtoul(argv[1],0,10), W=(unsigned)strtoul(argv[2],0,10);
  if(w0<2||W>55||w0>W)return 3;
  const uint64_t P=UINT64_C(3)<<(W-1),
      low=(UINT64_C(1)<<(w0-1))-1;
  Word X=0,Y=0;
  for(uint64_t n=0;n<P;++n) {
    Word T=(Y^(Word)n)-X;
    X=Y;Y=T;
    uint64_t z=(uint64_t)Y;
    if((z&low)==0) {
      for(unsigned w=w0;w<=W;++w) {
        uint64_t b=UINT64_C(1)<<(w-1);
        if(n<3*b&&(z&(b-1))==0) printf("M %u %"PRIu64" %u\n",w,n,(unsigned)((z>>(w-1))&1));
      }
      if(Y==0) printf("Z %"PRIu64"\n",n);
    }
    if((n&((UINT64_C(1)<<31)-1))==0) {
      fprintf(stderr,"STEP %"PRIu64" of %"PRIu64"\n",n,P);
      fflush(stderr);
    }
  }
  printf("LIMIT %"PRIu64"\n",P-1);
  return 0;
}