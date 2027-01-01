// Recherche locale (bain thermique) d'un mot de longueur L contenant toutes les permutations de N lettres
// comme sous-suites. Une passe de programmation dynamique donne le nombre EXACT de permutations manquantes
// pour les (L)*(N) insertions possibles dans un mot de longueur L-1.
//   A = nb d'ordres de S dont le plongement glouton finit en p ; X[c][S] = nb d'ordres de S en attente de la lettre c ;
//   B[p][S] = nb d'ordres de S contenus dans les positions >= p.
// Usage: hb <L> <graine> <secondes> <dossier> <Thaut> <Tbas> <pas_par_cycle> [mot_de_depart]
// Compiler avec -DN=11 (8, 9, 10 pour les tests).
#include <vector>
#include <random>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <string>
#include <fstream>
#include <sstream>
#include <algorithm>
using namespace std;
#ifndef N
#define N 11
#endif
typedef uint32_t u32; const int F=1<<N;
static u32 B[160][F], X[N][F]; static u32 FACT;
static int nx[160][N];
static inline u32 dot(const u32*x,const u32*b,int c){ // somme sur S sans c de x[S]*b[complement(S)\c]
  u32 s=0; int h=1<<c, full=F-1-h;
  for(int hi=0;hi<F;hi+=2*h){ const u32*xx=x+hi; const u32*bb=b+(full-hi); // S=hi+lo -> full-hi-lo
    for(int lo=0;lo<h;lo++) s+=xx[lo]*bb[-lo]; }
  return s; }
// miss[g][b] : permutations manquantes apres insertion de b dans l'intervalle g (avant la position g), g=0..m
static void eval(const vector<int>&w, vector<u32>&miss){
  int m=w.size(); // arriere
  memset(B[m],0,sizeof(B[m])); B[m][0]=1; for(int c=0;c<N;c++) nx[m][c]=m;
  for(int p=m-1;p>=0;p--){ int a=w[p],h=1<<a; memcpy(nx[p],nx[p+1],sizeof(nx[p])); nx[p][a]=p;
    // B[p][S] = somme_c B[nx(p,c)+1][S\c]; seul le terme c=a change par rapport a B[p+1]
    // terme ancien : B[nx(p+1,a)+1][S\a] (0 si absent), terme nouveau : B[p+1][S\a]
    const u32*q=B[p+1]; int o=nx[p+1][a]; const u32*old=o<m?B[o+1]:nullptr; u32*r=B[p];
    for(int hi=0;hi<F;hi+=2*h){ for(int lo=0;lo<h;lo++) r[hi+lo]=q[hi+lo];
      if(old) for(int lo=0;lo<h;lo++) r[hi+h+lo]=q[hi+h+lo]+q[hi+lo]-old[hi+lo];
      else for(int lo=0;lo<h;lo++) r[hi+h+lo]=q[hi+h+lo]+q[hi+lo]; } }
  // avant
  memset(X,0,sizeof(X)); for(int c=0;c<N;c++) X[c][0]=1;
  static u32 A[F]; u32 done=0; miss.assign((m+1)*N,0);
  for(int g=0;g<=m;g++){
    u32 t0[N],t1[N],sum=0; for(int c=0;c<N;c++){ int o=nx[g][c]; t0[c]=o<m?dot(X[c],B[o+1],c):0; t1[c]=dot(X[c],B[g],c); sum+=t0[c]; }
    for(int b=0;b<N;b++) miss[g*N+b]=FACT-done-(sum-t0[b]+t1[b]);
    if(g==m) break;
    int a=w[g],h=1<<a; memset(A,0,sizeof(A));
    for(int hi=0;hi<F;hi+=2*h) for(int lo=0;lo<h;lo++) A[hi+h+lo]=X[a][hi+lo];
    done+=A[F-1]; memset(X[a],0,sizeof(X[a]));
    for(int c=0;c<N;c++) if(c!=a){ u32*x=X[c]; for(int S=0;S<F;S++) x[S]+=A[S]; } // les S contenant c sont ignores par dot
  }
}
// comptage exact 64 bits des permutations manquantes (les tables u32 sont justes modulo 2^32 seulement ; utile des n=13)
static uint64_t exact(const vector<int>&w){ int m=w.size(); static uint64_t Y[N][F],A[F]; memset(Y,0,sizeof(Y)); for(int c=0;c<N;c++) Y[c][0]=1; uint64_t done=0,f=1; for(int i=2;i<=N;i++) f*=i;
  for(int g=0;g<m;g++){ int a=w[g],h=1<<a; memset(A,0,sizeof(A)); for(int S=0;S<F;S++) if(!(S&h)) A[S|h]=Y[a][S]; done+=A[F-1]; memset(Y[a],0,sizeof(Y[a]));
    for(int c=0;c<N;c++) if(c!=a) for(int S=0;S<F;S++) if(!(S>>c&1)) Y[c][S]+=A[S]; } return f-done; }
static bool complete(const vector<int>&w){ int m=w.size(); vector<int> e(F,0); vector<vector<int>> nn(m+2,vector<int>(N,m+1));
  for(int p=m-1;p>=0;p--){ nn[p]=nn[p+1]; nn[p][w[p]]=p+1; } for(int c=0;c<N;c++) nn[m][c]=nn[m+1][c]=m+1;
  for(int S=1;S<F;S++){ int x=0; for(int c=0;c<N;c++) if(S>>c&1) x=max(x,nn[e[S^(1<<c)]][c]); e[S]=x; } return e[F-1]<=m; }
int main(int argc,char**argv){
  int L=atoi(argv[1]); uint64_t seed=atoll(argv[2]); double T=atof(argv[3]); string out=argv[4]; double Th=atof(argv[5]),Tl=atof(argv[6]); long cyc=atol(argv[7]);
  mt19937_64 R(seed); FACT=1; for(int i=2;i<=N;i++) FACT*=i;
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<int> init; if(argc>8){ ifstream f(argv[8]); int x; while(f>>x) init.push_back(x-1); }
  vector<u32> ms; vector<double> pr; u32 gbest=~0u; long steps=0,cycles=0,found=0;
  while(el()<T){
    vector<int> w=init;
    if(w.empty()) while((int)w.size()<L){ int p[N]; for(int i=0;i<N;i++)p[i]=i; shuffle(p,p+N,R); for(int i=0;i<N&&(int)w.size()<L;i++) w.push_back(p[i]); }
    while((int)w.size()>L) w.erase(w.begin()+R()%w.size());
    if(exact(w)>>32){ fprintf(stderr,"depart rejete\n"); continue; } // au-dela, les u32 seraient ambigus
    u32 cb=~0u; vector<int> cbw;
    for(long s=0;s<cyc;s++){ if(s%256==0&&el()>T) break;
      double te=Th*pow(Tl/Th,(double)s/cyc);
      int d=R()%L; w.erase(w.begin()+d); eval(w,ms); steps++;
      // E = log(1+manquantes) ; insertions equivalentes (b juste avant/apres un b) comptees deux fois, sans consequence
      double mn=1e9; int K=ms.size(); pr.resize(K); for(int i=0;i<K;i++){ pr[i]=log(1.0+ms[i]); mn=min(mn,pr[i]); }
      double z=0; for(int i=0;i<K;i++){ double q=(pr[i]-mn)/te; pr[i]=q>30?0:exp(-q); z+=pr[i]; }
      double u=z*((R()>>11)*0x1.0p-53); int k=0; while(k<K-1&&(u-=pr[k])>=0) k++; while(pr[k]==0) k--;
      w.insert(w.begin()+k/N,k%N); u32 v=ms[k];
      if(v<cb){ cb=v; cbw=w; }
      if(v==0) break;
    }
    cycles++; if(!cbw.empty()&&exact(cbw)!=cb){ printf("ERREUR comptage %u\n",cb); fflush(stdout); return 1; }
    if(cb<gbest||cb==0){ gbest=min(gbest,cb); printf("%.0fs cycle=%ld pas=%ld manquantes=%u complet=%d :",el(),cycles,steps,cb,(int)complete(cbw)); for(int x:cbw) printf(" %d",x+1); printf("\n"); fflush(stdout); }
    else if(cycles%2==0){ printf("%.0fs cycle=%ld pas=%ld ce_cycle=%u record=%u trouves=%ld\n",el(),cycles,steps,cb,gbest,found); fflush(stdout); }
    if(cb==0||cb<=60){ if(cb==0)found++; ofstream o(out+"/n"+to_string(N)+"_L"+to_string(L)+"_m"+to_string(cb)+"_g"+to_string(seed)+"_c"+to_string(cycles)+".txt"); for(size_t i=0;i<cbw.size();i++) o<<(i?" ":"")<<cbw[i]+1; o<<"\n"; }
  }
  printf("fin cycles=%ld pas=%ld record=%u trouves=%ld\n",cycles,steps,gbest,found);
}
