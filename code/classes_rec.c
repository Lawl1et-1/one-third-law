/* Second, independent check of C0, C4 and C5 over ALL commutation classes, n <= 8.

   Written separately, from the definitions only, by an AI assistant that was not
   shown the other programs.

   Differences from classes_bfs.c:
     * the classes are listed by a recursion over lexicographic normal forms (a word
       is kept if no letter can be moved to the left past a larger one by
       commutations), so Matsumoto's theorem is not needed;
     * the full quantitative bounds are tested, not only the signs:
       eps(ab,ac) <= -(b-a), eps(ac,bc) <= -(c-b), eps(ab,bc) >= 1, eps(ab,cd) = 0,
       and min(eps(ac,bd), eps(ad,bc)) <= -(c-b).

   Build : gcc -O3 -march=native -o classes_rec classes_rec.c
   Run   : ./classes_rec 7            all classes for n = 7 (about 1 s)
           ./classes_rec 8 0 4        every 4th class, starting from class 0; run the
                                      parts 0, 1, 2 and 3 in parallel for all of n = 8 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define MAXN 12
#define MAXW 64            /* 2^12 inputs / 64 */
static int n,N,W; static int w[70]; static int P[70],Q[70];
static u64 init[MAXN][MAXW];
static long long nwords=0,bad=0; static long long synhist[2000]; static int maxsyn=0;
static int popc(u64 x){int c=0;while(x){x&=x-1;c++;}return c;}
static unsigned char pc16[65536];
static int cnt(u64 x){return pc16[x&65535]+pc16[(x>>16)&65535]+pc16[(x>>32)&65535]+pc16[x>>48];}
static void mk(void){int j,x;for(x=0;x<65536;x++)pc16[x]=popc(x);W=((1<<n)+63)/64;memset(init,0,sizeof init);
  for(x=0;x<(1<<n);x++)for(j=0;j<n;j++)if((x>>j)&1)init[j][x>>6]|=1ULL<<(x&63);}
static void app(u64 s[MAXN][MAXW],int from,int to,int d1,int d2){int t,k;
  for(t=from;t<=to;t++)if(t!=d1&&t!=d2){u64*a=s[w[t]],*b=s[w[t]+1];for(k=0;k<W;k++){u64 x=a[k]&b[k],y=a[k]|b[k];a[k]=x;b[k]=y;}}}
/* number of unsorted outputs: exists j: wire j has 1 and wire j+1 has 0 */
static int unsorted(u64 s[MAXN][MAXW]){int k,j,c=0;for(k=0;k<W;k++){u64 u=0;for(j=0;j+1<n;j++)u|=s[j][k]&~s[j+1][k];c+=cnt(u);}return c;}
static void cpy(u64 a[MAXN][MAXW],u64 b[MAXN][MAXW]){int j;for(j=0;j<n;j++)memcpy(a[j],b[j],W*sizeof(u64));}
static int eps[MAXN][MAXN][MAXN][MAXN];
static void test(void){
  static u64 pre[MAXN][MAXW],s1[MAXN][MAXW],s2[MAXN][MAXW];static int D1[70];static int D2[70][70];
  int e,f,t,syn=0;int seq[MAXN];for(t=0;t<n;t++)seq[t]=t;
  for(t=1;t<=N;t++){int i=w[t];int a=seq[i],b=seq[i+1];if(a>=b){printf("not reduced\n");exit(1);}P[t]=a;Q[t]=b;seq[i]=b;seq[i+1]=a;}
  for(t=0;t<n;t++)if(seq[t]!=n-1-t){printf("not w0\n");exit(1);}
  cpy(pre,init);cpy(s1,init);app(s1,1,N,0,0);if(unsorted(s1)){printf("full network fails\n");bad++;}
  for(e=1;e<=N;e++){ /* pre = state after letters 1..e-1 */
    static u64 q[MAXN][MAXW];
    cpy(s1,pre);app(s1,e+1,N,0,0);D1[e]=unsorted(s1);
    cpy(q,pre);
    for(f=e+1;f<=N;f++){ /* q = state without e after letters ..f-1 */
      cpy(s2,q);app(s2,f+1,N,0,0);D2[e][f]=unsorted(s2);
      app(q,f,f,0,0);}
    app(pre,e,e,0,0);}
  for(e=1;e<=N;e++)for(f=e+1;f<=N;f++){int v=D2[e][f]-D1[e]-D1[f];if(v>0)syn++;eps[P[e]][Q[e]][P[f]][Q[f]]=v;eps[P[f]][Q[f]][P[e]][Q[e]]=v;}
  {int a,b,c,d;for(a=0;a<n;a++)for(b=a+1;b<n;b++)for(c=b+1;c<n;c++){
     if(!(eps[a][b][a][c]<=-(b-a)))bad++;if(!(eps[a][c][b][c]<=-(c-b)))bad++;if(!(eps[a][b][b][c]>=1))bad++;
     for(d=c+1;d<n;d++){int x=eps[a][c][b][d],y=eps[a][d][b][c];if(eps[a][b][c][d]!=0)bad++;if(!((x<=-(c-b))||(y<=-(c-b))))bad++;}}}
  if(syn>(n+1)*n*(n-1)*(n-2)/24)bad++;
  if(3*((n+1)*n*(n-1)*(n-2)/24)!=N*(N-1)/2)bad++;
  if(syn>maxsyn)maxsyn=syn;synhist[syn]++;nwords++;}
static int seq0[MAXN];
static int part=0,parts=1;static long long idx=0;static void rec(int len){int i,j; /* lexicographic normal forms: one word per commutation class */
  if(len==N){if((idx++)%parts==part)test();return;}
  for(i=0;i<n-1;i++)if(seq0[i]<seq0[i+1]){int ok=1;
    for(j=len;j>=1;j--){int d=w[j]-i;if(d<0)d=-d;if(d<2)break;if(w[j]>i){ok=0;break;}}
    if(!ok)continue;
    {int x=seq0[i];seq0[i]=seq0[i+1];seq0[i+1]=x;w[len+1]=i;rec(len+1);x=seq0[i];seq0[i]=seq0[i+1];seq0[i+1]=x;}}}
int main(int c,char**v){int i;
  if(c<2||(n=atoi(v[1]))<3||n>8){fprintf(stderr,"usage: classes_rec n [part parts]   (3 <= n <= 8)\n");return 1;}
  if(c>3){part=atoi(v[2]);parts=atoi(v[3]);}
  N=n*(n-1)/2;mk();for(i=0;i<n;i++)seq0[i]=i;
  rec(0);
  printf("n=%d: %lld classes in all, %lld tested here, violations of C0, C4, C5: %lld, largest syn %d, C(n+1,4) = %d\n",
         n,idx,nwords,bad,maxsyn,(n+1)*n*(n-1)*(n-2)/24);
  return bad!=0;}
