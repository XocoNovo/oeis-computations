/* Réserve primitive gloutonne de valeurs q(m) (partitions en parts distinctes)
   et lemme de croissance : vérifie la conjecture (A) de Sun (OEIS A000009) sur [LO, HI].
   Usage : ./reserve N [indices_out]
   q(n) par la récurrence Q(x)E(x) = E(x^2) (pentagonale), en GMP.
   Glouton : indices m >= M0 (q(m) >= 15) par ordre croissant ; on écarte q(m) si un élément retenu le divise.
   Base : les éléments retenus d'indice <= BASE_MAX ; on vérifie que leurs sommes de sous-ensembles couvrent [LO, S-LO].
   Croissance : si [LO,HI] est couvert, W = HI-LO+1, et t (retenu, plus grand que tous les autres) vérifie t <= W,
   alors [LO, HI+t] est couvert. */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#define M0 12
#define BASE_MAX 47
int main(int argc,char**argv){
  long N=atol(argv[1]); FILE*fo=argc>2?fopen(argv[2],"w"):NULL;
  double t0=omp_get_wtime();
  mpz_t*q=malloc((N+1)*sizeof(mpz_t));
  for(long n=0;n<=N;n++){
    mpz_init(q[n]);
    for(long j=1;;j++){ long g1=j*(3*j-1)/2, g2=j*(3*j+1)/2; if(g1>n)break;
      int s=(j&1)?1:-1;
      if(s>0)mpz_add(q[n],q[n],q[n-g1]); else mpz_sub(q[n],q[n],q[n-g1]);
      if(g2<=n){ if(s>0)mpz_add(q[n],q[n],q[n-g2]); else mpz_sub(q[n],q[n],q[n-g2]); } }
    /* second membre : coefficient de x^n dans E(x^2) */
    if(n%2==0){ long h=n/2; if(h==0) mpz_add_ui(q[n],q[n],1); else
      for(long j=1;;j++){ long g1=j*(3*j-1)/2,g2=j*(3*j+1)/2; if(g1>h)break;
        if(g1==h||g2==h){ if(j&1) mpz_sub_ui(q[n],q[n],1); else mpz_add_ui(q[n],q[n],1);} } }
  }
  fprintf(stderr,"q calculé jusqu'à %ld en %.1f s ; q(100)=",N,omp_get_wtime()-t0); mpz_out_str(stderr,10,q[100]); fprintf(stderr,"\n");
  long*R=malloc((N+1)*sizeof(long)); long nr=0, nrej=0; unsigned long long pairs=0;
  for(long m=M0;m<=BASE_MAX;m++){ int div=0; for(long k=0;k<nr;k++){pairs++; if(mpz_divisible_p(q[m],q[R[k]])){div=1;break;}} if(div)nrej++; else R[nr++]=m; }
  long S=0; for(long k=0;k<nr;k++) S+=mpz_get_si(q[R[k]]);
  char*bs=calloc(S+1,1); bs[0]=1; for(long k=0;k<nr;k++){long v=mpz_get_si(q[R[k]]); for(long x=S;x>=v;x--) if(bs[x-v]) bs[x]=1;}
  long LO=-1,run=0,best=0,bLO=0; for(long x=0;x<=S;x++){ if(bs[x]){ if(!run)LO=x; run++; if(run>best){best=run;bLO=LO;} } else run=0; }
  long lo=bLO, hi=bLO+best-1;
  printf("base: %ld valeurs (indices %d..%d), %ld écartées, somme %ld, plus longue plage couverte [%ld,%ld]\n",nr,M0,BASE_MAX,nrej,S,lo,hi);
  mpz_t HI,W; mpz_init_set_si(HI,hi); mpz_init(W);
  long chk[]={3000,30000,100000,200000,300000,400000,500000};
  for(long m=BASE_MAX+1;m<=N;m++){
    long first=-1;
    long pre = nr<64?nr:64;
    for(long k=0;k<pre;k++) if(mpz_divisible_p(q[m],q[R[k]])){first=k;break;}
    if(first<0 && nr>pre){
      long f=nr;
      #pragma omp parallel for schedule(dynamic,256) reduction(min:f)
      for(long k=pre;k<nr;k++){ if(k<f && mpz_divisible_p(q[m],q[R[k]])) if(k<f) f=k; }
      if(f<nr) first=f;
    }
    if(first>=0){ pairs+=first+1; nrej++; }
    else { pairs+=nr;
      mpz_sub_ui(W,HI,lo-1); /* W = HI-lo+1 */
      if(mpz_cmp(q[m],W)>0){ printf("ARRÊT: t > W à l'indice %ld\n",m); break; }
      mpz_add(HI,HI,q[m]); R[nr++]=m; }
    for(int c=0;c<7;c++) if(m==chk[c]){
      printf("indice %ld : retenues %ld, écartées %ld (part écartée %.1f %%), paires %llu, HI ≈ ",m,nr,nrej,100.0*nrej/(nr+nrej),pairs);
      mpz_out_str(stdout,10,HI)?0:0; printf("\n  chiffres de HI: %zu, temps %.0f s\n",mpz_sizeinbase(HI,10),omp_get_wtime()-t0); fflush(stdout);}
  }
  printf("FIN: indice max %ld, retenues %ld, écartées %ld, paires testées %llu\n",N,nr,nrej,pairs);
  if(fo){ for(long k=0;k<nr;k++) fprintf(fo,"%ld\n",R[k]); fclose(fo);}
  printf("temps total %.0f s\n",omp_get_wtime()-t0); return 0; }
