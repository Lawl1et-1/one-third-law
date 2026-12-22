/* Exhaustive check of the "one-third law" over ALL reduced words of w0 in S_n.
   A word = sequence of adjacent comparators (i,i+1) of length N=n(n-1)/2 that sorts.
   For each word: D(a) for each single deletion, D(a,b) for each pair; count
   synergistic (eps>0), additive (eps=0), antagonistic (eps<0) pairs.
   Usage: ./exhaustive n   (n<=6 exhaustive in seconds; n=7 is ~1.1e9 words) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n,N,w[64],perm[16];
static uint64_t W0[16];
static long long words=0,maxsyn=-1,minsyn=1LL<<60,eqthird=0;
static long long histsyn[4096],histadd[4096];
static int D1[64];
static int fails(int skipa,int skipb){
  uint64_t W[16];memcpy(W,W0,sizeof W);
  for(int k=0;k<N;k++){if(k==skipa||k==skipb)continue;int i=w[k];
    uint64_t a=W[i],b=W[i+1];W[i]=a&b;W[i+1]=a|b;}
  uint64_t bad=0;for(int i=0;i<n-1;i++)bad|=W[i]&~W[i+1];
  return __builtin_popcountll(bad);
}
static void visit(void){
  words++;
  for(int a=0;a<N;a++)D1[a]=fails(a,-1);
  long long syn=0,add=0;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){int e=fails(a,b)-D1[a]-D1[b];if(e>0)syn++;else if(e==0)add++;}
  histsyn[syn]++;histadd[add]++;
  if(syn>maxsyn)maxsyn=syn; if(syn<minsyn)minsyn=syn;
  if(3*syn==(long long)N*(N-1)/2)eqthird++;
  if(3*syn>(long long)N*(N-1)/2){printf("COUNTEREXAMPLE syn=%lld word:",syn);for(int k=0;k<N;k++)printf(" %d",w[k]);puts("");}
}
static void rec(int d){
  if(d==N){visit();return;}
  for(int i=0;i<n-1;i++)if(perm[i]<perm[i+1]){
    int t=perm[i];perm[i]=perm[i+1];perm[i+1]=t;w[d]=i;rec(d+1);
    t=perm[i];perm[i]=perm[i+1];perm[i+1]=t;}
}
int main(int c,char**v){
  n=atoi(v[1]);N=n*(n-1)/2;
  if(n>6){fprintf(stderr,"n>6: use sampling\n");return 1;}
  for(int i=0;i<n;i++){perm[i]=i;W0[i]=0;for(int x=0;x<(1<<n);x++)if(x>>i&1)W0[i]|=1ULL<<x;}
  rec(0);
  long long P=(long long)N*(N-1)/2;
  printf("n=%d words=%lld pairs=%lld third=%lld C(n+1,4)=%lld maxsyn=%lld minsyn=%lld words_at_exactly_third=%lld\n",
    n,words,P,P/3,(long long)(n+1)*n*(n-1)*(n-2)/24,maxsyn,minsyn,eqthird);
  printf(" synergistic-count histogram:");for(int s=0;s<=P;s++)if(histsyn[s])printf(" %d:%lld",s,histsyn[s]);puts("");
  printf(" additive-count histogram:");for(int s=0;s<=P;s++)if(histadd[s])printf(" %d:%lld",s,histadd[s]);puts("");
}
