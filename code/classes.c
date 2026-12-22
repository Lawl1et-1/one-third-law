/* Groups all reduced words of w0 (n<=6) into commutation classes (lexicographic
   normal form) and checks that the synergy count is constant on each class. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n,N,w[64],perm[16];static uint64_t W0[16];
#define HS (1<<20)
static char keys[HS][16];static int used[HS],synv[HS];static long nclass=0,eqc=0,bad=0;
static int fails(const int*ww,int sa,int sb){uint64_t W[16];memcpy(W,W0,sizeof W);
 for(int k=0;k<N;k++){if(k==sa||k==sb)continue;int i=ww[k];uint64_t a=W[i],b=W[i+1];W[i]=a&b;W[i+1]=a|b;}
 uint64_t x=0;for(int i=0;i<n-1;i++)x|=W[i]&~W[i+1];return __builtin_popcountll(x);}
static void nf(const int*ww,char*out){int rem[64],m=N;for(int k=0;k<N;k++)rem[k]=ww[k];
 for(int p=0;p<N;p++){int best=-1,bi=-1;for(int k=0;k<m;k++){int ok=1;for(int j=0;j<k;j++)if(abs(rem[j]-rem[k])<=1){ok=0;break;}
  if(ok&&(best<0||rem[k]<best)){best=rem[k];bi=k;}}
  out[p]='a'+best;for(int k=bi;k<m-1;k++)rem[k]=rem[k+1];m--;}out[N]=0;}
static void visit(void){int D1[64];for(int a=0;a<N;a++)D1[a]=fails(w,a,-1);int syn=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)if(fails(w,a,b)-D1[a]-D1[b]>0)syn++;
 char k[16];nf(w,k);uint64_t h=1469598103934665603ULL;for(int i=0;k[i];i++)h=(h^k[i])*1099511628211ULL;
 unsigned s=h&(HS-1);while(used[s]&&strcmp(keys[s],k))s=(s+1)&(HS-1);
 if(!used[s]){used[s]=1;strcpy(keys[s],k);synv[s]=syn;nclass++;if(3*syn==N*(N-1)/2)eqc++;}
 else if(synv[s]!=syn)bad++;}
static void rec(int d){if(d==N){visit();return;}for(int i=0;i<n-1;i++)if(perm[i]<perm[i+1]){
 int t=perm[i];perm[i]=perm[i+1];perm[i+1]=t;w[d]=i;rec(d+1);t=perm[i];perm[i]=perm[i+1];perm[i+1]=t;}}
int main(int c,char**v){n=atoi(v[1]);N=n*(n-1)/2;for(int i=0;i<n;i++){perm[i]=i;for(int x=0;x<(1<<n);x++)if(x>>i&1)W0[i]|=1ULL<<x;}
 rec(0);printf("n=%d commutation_classes=%ld classes_at_one_third=%ld classes_with_inconsistent_syn=%ld\n",n,nclass,eqc,bad);}
