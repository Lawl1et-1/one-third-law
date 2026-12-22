/* Independent check of Lemma 3 (a), (b), (c) on ALL reduced words of w0, n <= 6.

   Written separately, from the definitions only, by an AI assistant that was not
   shown the other programs. The "mutants" are deliberately wrong variants of the formula
   for G_ef: the last column shows that the test detects each of them.

   Build : gcc -O3 -march=native -o lemma3_all_words lemma3_all_words.c
   Run   : ./lemma3_all_words 6 */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static int n,N,cur[8],w[20],lineTop[20],lineBot[20]; static unsigned Lm[20],Rm[20];
static u64 GT[64][8][16]; /* GT[A][k][v] = {x : |x|=k, phi_A(x) > v} as a bitmask over x */
static u64 inp[8]; static u64 K[8];
static double words,pairs,bad,mutsub[10],mutdiff[10];
static int pc(unsigned a){int c=0; while(a){c+=a&1;a>>=1;} return c;}
static u64 unsorted_without(int e,int f){ u64 v[8],u=0; int t,i; for(i=0;i<n;i++) v[i]=inp[i];
  for(t=1;t<=N;t++) if(t!=e&&t!=f){ u64 a,b; i=w[t]; a=v[i]; b=v[i+1]; v[i]=a&b; v[i+1]=a|b; }
  for(i=0;i+1<n;i++) u|=v[i]&~v[i+1]; return u; }
static void word(void){ int s[8],i,t,e,f,k; unsigned pre; u64 Fe[20];
  for(i=0;i<n;i++) s[i]=i; words++;
  for(t=1;t<=N;t++){ i=w[t]; pre=0; for(k=0;k<i;k++) pre|=1u<<s[k]; lineTop[t]=s[i]; lineBot[t]=s[i+1];
    Lm[t]=pre|(1u<<s[i]); Rm[t]=pre|(1u<<s[i+1]); k=s[i]; s[i]=s[i+1]; s[i+1]=k; }
  if(unsorted_without(0,0)) { bad++; printf("full network fails\n"); }
  for(e=1;e<=N;e++){ u64 d=unsorted_without(e,0),a1=0,a2=0; Fe[e]=d;
    for(k=0;k<=n;k++){ unsigned mk=(1u<<k)-1; a1|=GT[Lm[e]][k][pc(Rm[e]&mk)];
      if(lineTop[e]<k&&k<=lineBot[e]){ int v=pc(Lm[e]&mk); a2|= v>0? (GT[Lm[e]][k][v-1]&~GT[Lm[e]][k][v]) : 0; } }
    if(d!=a1||d!=a2) bad++; }
  for(e=1;e<=N;e++) for(f=e+1;f<=N;f++){ u64 d=unsorted_without(e,f),G=0,M[8]={0},un=Fe[e]|Fe[f]; int j;
    for(k=0;k<=n;k++){ unsigned mk=(1u<<k)-1, L=Lm[e],R=Rm[e],L2=Lm[f],R2=Rm[f]; int thr=pc(R&~L2)+pc(R2&mk);
      G|=GT[L][k][thr];
      M[0]|=GT[L][k][pc(R&~R2)+pc(R2&mk)]; M[1]|=GT[L][k][pc(L&~L2)+pc(R2&mk)];
      M[2]|=GT[L][k][pc(R&~L2)+pc(L2&mk)]; M[3]|=GT[R][k][thr];
      M[4]|= thr>0?GT[L][k][thr-1]:K[k];     /* >= instead of > */
      M[5]|=GT[L][k][pc(R2&mk)];             /* |R_e \ L_f| dropped */
      M[6]|=GT[L][k][pc(L2&~R)+pc(R2&mk)];   /* difference taken the wrong way round */
      M[7]|=GT[L][k][pc(L2&~R2)+pc(R2&mk)]; }
    pairs++; if(d!=(un|G)) bad++;
    if(pc((unsigned)(d&0xffffffffu))+pc((unsigned)(d>>32)) - pc((unsigned)(Fe[e]&0xffffffffu))-pc((unsigned)(Fe[e]>>32))
       - pc((unsigned)(Fe[f]&0xffffffffu))-pc((unsigned)(Fe[f]>>32))
       != pc((unsigned)((G&~un)&0xffffffffu))+pc((unsigned)((G&~un)>>32)) - pc((unsigned)((Fe[e]&Fe[f])&0xffffffffu))-pc((unsigned)((Fe[e]&Fe[f])>>32))) bad++;
    for(j=0;j<8;j++){ mutsub[j]+=((M[j]&~un)==0); mutdiff[j]+=(d!=(un|M[j])); } } }
static void rec(int d){ int i,a; if(d>N){word();return;}
  for(i=0;i+1<n;i++) if(cur[i]<cur[i+1]){ a=cur[i];cur[i]=cur[i+1];cur[i+1]=a; w[d]=i; rec(d+1); a=cur[i];cur[i]=cur[i+1];cur[i+1]=a; } }
int main(int argc,char**argv){ unsigned a,x; int j,k,v,i; n=atoi(argv[1]); N=n*(n-1)/2;
  for(x=0;x<(1u<<n);x++){ for(i=0;i<n;i++) if((x>>i)&1) inp[i]|=1ULL<<x; K[pc(x)]|=1ULL<<x; }
  for(a=0;a<(1u<<n);a++) for(x=0;x<(1u<<n);x++){ int best=-99; for(j=0;j<=n;j++){ unsigned mj=(1u<<j)-1; int c=pc(x&mj)-pc(mj&~a); if(c>best)best=c; }
    for(v=0;v<16;v++) if(best>v) GT[a][pc(x)][v]|=1ULL<<x; }
  for(i=0;i<n;i++) cur[i]=i; rec(1);
  printf("n=%d ALL %.0f reduced words, %.0f pairs: violations of Lemma 3 (a),(b),(c): %.0f\n",n,words,pairs,bad);
  for(j=0;j<8;j++) printf("  mutant %d: contained in Fe u Ff for %.0f of the pairs, wrong F_ef for %.0f pairs\n",j,mutsub[j],mutdiff[j]);
  return 0; }
