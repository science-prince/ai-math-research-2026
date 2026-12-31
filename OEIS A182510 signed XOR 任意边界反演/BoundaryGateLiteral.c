
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct query { uint64_t n; uint64_t a; };
int order(const void *aa,const void *bb) {
  uint64_t a=((const struct query *)aa)->n,b=((const struct query *)bb)->n;
  return (a>b)-(a<b);
}
int main(void) {
  struct query q[32768]; size_t count=0;
  while (count<32768 && scanf("%"SCNu64,&q[count].n)==1) ++count;
  if (count==32768 || count==0) return 2;
  qsort(q,count,sizeof(*q),order);
  uint64_t X=0,Y=0,t=0;
  for (size_t i=0;i<count;++i) {
    const uint64_t goal=q[i].n;
    while (t<=goal) {
      uint64_t Z=(Y^t)-X;
      X=Y;Y=Z;++t;
    }
    printf("%"PRIu64" %"PRIu64"\n",goal,Y);
  }
}