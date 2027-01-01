// Version rapide de hb.cpp (meme principe : retirer un symbole, compter exactement les permutations manquantes
// pour toutes les reinsertions, tirer selon exp(-log(1+manquantes)/T)).
//  - tables indexees par le complementaire, sommes incrementales, blocs de 64 sous-ensembles nuls sautes ;
//  - symbole a retirer tire avec un poids (1+M_d)^(-ALPHA), M_d = manquantes apres son retrait (ALPHA=0 : uniforme) ;
//  - 64 bits au debut, 32 bits ensuite ; pour N>=13, chaque changement de mot est recompte en 64 bits.
// Usage: rapide <L> <graine> <secondes> <dossier> <Thaut> <Tbas> <pas_par_cycle> <ALPHA> [mot_de_depart]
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
#include <algorithm>
using namespace std;
#ifndef N
#define N 11
#endif
typedef uint32_t u32; typedef uint64_t u64; const int F=1<<N, K=64, NB=F/K, MAXL=256;
static u64 FACT;
template<class U> struct Tab{ typedef U V __attribute__((vector_size(8*sizeof(U)))); alignas(64) U B[MAXL][F], X[N][F], A[F]; uint8_t fB[MAXL][NB], fX[N][NB], fA[NB]; };
static Tab<u32> T32; static Tab<u64> T64; template<class U> Tab<U>&tab(); template<> Tab<u32>&tab(){return T32;} template<> Tab<u64>&tab(){return T64;}
static int nx[MAXL][N];
template<class U,class V> static inline U hs(V v){ U s=0; for(int i=0;i<8;i++) s+=v[i]; return s; }
// un bloc : (option) x+=a ; t1+=x*b1 ; t0+=a*b0 , indices S sans c, b lus en S|c
template<int LC,bool ADD,bool W1,bool W0,class U> static inline void blk(U*x,const U*a,const U*b1,const U*b0,U&t1,U&t0){
  typedef typename Tab<U>::V V; V s1{},s0{};
  const V* va=(const V*)a; V*vx=(V*)x; const V*v1=(const V*)b1; const V*v0=(const V*)b0;
  for(int i=0;i<8;i++){
    if(LC>=3&&LC<6&&(i>>(LC-3)&1)) continue;
    int j=(LC>=3&&LC<6)?i|(1<<(LC>=3&&LC<6?LC-3:0)):i; V y=vx[i];
    if(ADD){ y+=va[i]; vx[i]=y; }
    if(LC>=3){ if(W1) s1+=y*v1[j]; if(W0) s0+=va[i]*v0[j]; }
    else { V p,q{};
      if(LC==0){ if(W1){p=__builtin_shufflevector(v1[i],v1[i],1,1,3,3,5,5,7,7);} if(W0) q=__builtin_shufflevector(v0[i],v0[i],1,1,3,3,5,5,7,7); }
      else if(LC==1){ if(W1){p=__builtin_shufflevector(v1[i],v1[i],2,3,2,3,6,7,6,7);} if(W0) q=__builtin_shufflevector(v0[i],v0[i],2,3,2,3,6,7,6,7); }
      else { if(W1){p=__builtin_shufflevector(v1[i],v1[i],4,5,6,7,4,5,6,7);} if(W0) q=__builtin_shufflevector(v0[i],v0[i],4,5,6,7,4,5,6,7); }
      const U z=0,o=~(U)0; const V m= LC==0?V{o,z,o,z,o,z,o,z}: LC==1?V{o,o,z,z,o,o,z,z}:V{o,o,o,o,z,z,z,z};
      if(W1) s1+=(y&m)*p; if(W0) s0+=(va[i]&m)*q; } }
  if(W1) t1+=hs<U>(s1); if(W0) t0+=hs<U>(s0); }
// lettre c : ajoute A a X[c], t1 = X[c].B[p1], t0 += A.B[p0]
template<int LC,bool W1,class U> static inline void lettre(Tab<U>&T,int c,int p1,int p0,U&t1,U&t0){
  int hb=c>=6?1<<(c-6):0; U*X=T.X[c]; uint8_t*fx=T.fX[c];
  for(int k=0;k<NB;k++){ if(hb&&(k&hb)) continue; int kb=k|hb; bool fa=T.fA[k]; if(fa) fx[k]=1; else if(!W1||!fx[k]) continue;
    bool w1=W1&&T.fB[p1][kb], w0=p0>=0&&fa&&T.fB[p0][kb]; const U*b1=W1?T.B[p1]+kb*K:nullptr,*b0=p0>=0?T.B[p0]+kb*K:nullptr; U*x=X+k*K; const U*a=T.A+k*K;
    if(fa){ if(w1){ if(w0) blk<LC,1,1,1>(x,a,b1,b0,t1,t0); else blk<LC,1,1,0>(x,a,b1,b0,t1,t0); } else { if(w0) blk<LC,1,0,1>(x,a,b1,b0,t1,t0); else blk<LC,1,0,0>(x,a,b1,b0,t1,t0); } }
    else if(w1) blk<LC,0,1,0>(x,a,b1,b0,t1,t0); } }
template<bool W1,class U> static inline void lettre_(Tab<U>&T,int c,int p1,int p0,U&t1,U&t0){ switch(c){
  case 0: lettre<0,W1>(T,c,p1,p0,t1,t0);break; case 1: lettre<1,W1>(T,c,p1,p0,t1,t0);break; case 2: lettre<2,W1>(T,c,p1,p0,t1,t0);break;
  case 3: lettre<3,W1>(T,c,p1,p0,t1,t0);break; case 4: lettre<4,W1>(T,c,p1,p0,t1,t0);break; case 5: lettre<5,W1>(T,c,p1,p0,t1,t0);break; default: lettre<6,W1>(T,c,p1,p0,t1,t0); } }
template<class U> static void arriere(Tab<U>&T,const vector<int>&w){ int m=w.size(); memset(T.B[m],0,sizeof(T.B[m])); memset(T.fB[m],0,NB); T.B[m][F-1]=1; T.fB[m][NB-1]=1;
  for(int c=0;c<N;c++) nx[m][c]=m;
  for(int p=m-1;p>=0;p--){ int a=w[p],h=1<<a; memcpy(nx[p],nx[p+1],sizeof(nx[p])); nx[p][a]=p; int o=nx[p+1][a]; const U*q=T.B[p+1],*old=o<m?T.B[o+1]:nullptr; U*r=T.B[p];
    for(int hi=0;hi<F;hi+=2*h){ if(old) for(int l=0;l<h;l++) r[hi+l]=q[hi+l]+q[hi+h+l]-old[hi+h+l]; else for(int l=0;l<h;l++) r[hi+l]=q[hi+l]+q[hi+h+l]; memcpy(r+hi+h,q+hi+h,h*sizeof(U)); }
    for(int k=0;k<NB;k++){ U z=0; for(int i=0;i<K;i++) z|=r[k*K+i]; T.fB[p][k]=z!=0; } } }
template<class U> static void debut(Tab<U>&T){ memset(T.X,0,sizeof(T.X)); memset(T.fX,0,sizeof(T.fX)); for(int c=0;c<N;c++){ T.X[c][0]=1; T.fX[c][0]=1; } }
template<class U> static void prendA(Tab<U>&T,int a){ int h=1<<a; U*x=T.X[a]; uint8_t*fx=T.fX[a]; memset(T.fA,0,NB);
  if(a>=6){ int hb=h>>6; for(int k=0;k<NB;k++){ if(k&hb) continue; if(fx[k]){ memcpy(T.A+(k|hb)*K,x+k*K,K*sizeof(U)); T.fA[k|hb]=1; } } }
  else for(int k=0;k<NB;k++) if(fx[k]){ U*A=T.A+k*K; const U*y=x+k*K; for(int i=0;i<K;i++) A[i]=(i&h)?y[i^h]:0; T.fA[k]=1; }
  for(int k=0;k<NB;k++) if(fx[k]){ memset(x+k*K,0,K*sizeof(U)); fx[k]=0; } }
// miss[g*N+b] : manquantes apres insertion de b avant la position g
template<class U> static void insertions(const vector<int>&w,vector<u64>&miss){ Tab<U>&T=tab<U>(); int m=w.size(); arriere(T,w); debut(T); miss.resize((m+1)*N); U done=0,t0[N],t1[N];
  for(int c=0;c<N;c++){ t0[c]=nx[0][c]<m?T.B[nx[0][c]+1][1<<c]:0; t1[c]=T.B[0][1<<c]; }
  for(int g=0;;g++){ U sum=done; for(int c=0;c<N;c++) sum+=t0[c]; for(int b=0;b<N;b++) miss[g*N+b]=(U)((U)FACT-(sum-t0[b]+t1[b])); if(g==m) break;
    int a=w[g]; prendA(T,a); if(T.fA[NB-1]) done+=T.A[F-1]; t0[a]=t1[a]=0;
    for(int c=0;c<N;c++) if(c!=a){ int o=nx[g+1][c]; t1[c]=0; lettre_<true>(T,c,g+1,o<m?o+1:-1,t1[c],t0[c]); } } }
// md[g] : manquantes apres retrait de la position g
template<class U> static void retraits(const vector<int>&w,vector<u64>&md){ Tab<U>&T=tab<U>(); int m=w.size(); arriere(T,w); debut(T); md.resize(m); U done=0,t0[N];
  for(int c=0;c<N;c++) t0[c]=nx[0][c]<m?T.B[nx[0][c]+1][1<<c]:0;
  for(int g=0;g<m;g++){ int a=w[g],o=nx[g+1][a]; prendA(T,a); U sum=done; for(int c=0;c<N;c++) if(c!=a) sum+=t0[c];
    if(o<m){ U s=0; const U*b=T.B[o+1]; for(int k=0;k<NB;k++) if(T.fA[k]) for(int i=0;i<K;i++) s+=T.A[k*K+i]*b[k*K+i]; sum+=s; } // A[S|a].B[S|a]
    md[g]=(U)((U)FACT-sum); if(T.fA[NB-1]) done+=T.A[F-1]; t0[a]=0; U z=0;
    for(int c=0;c<N;c++) if(c!=a){ int q=nx[g+1][c]; lettre_<false>(T,c,0,q<m?q+1:-1,z,t0[c]); } } }
static u64 exact(const vector<int>&w){ Tab<u64>&T=T64; debut(T); u64 done=0; for(int a:w){ prendA(T,a); if(T.fA[NB-1]) done+=T.A[F-1];
    for(int c=0;c<N;c++) if(c!=a){ int hb=c>=6?1<<(c-6):0; for(int k=0;k<NB;k++) if(T.fA[k]&&!(k&hb)){ u64*x=T.X[c]+k*K; const u64*y=T.A+k*K; for(int i=0;i<K;i++) x[i]+=y[i]; T.fX[c][k]=1; } } } return FACT-done; }
int main(int argc,char**argv){ int L=atoi(argv[1]); u64 seed=atoll(argv[2]); double Tm=atof(argv[3]); string out=argv[4]; double Th=atof(argv[5]),Tl=atof(argv[6]); long cyc=atol(argv[7]); double AL=atof(argv[8]);
  mt19937_64 R(seed); FACT=1; for(int i=2;i<=N;i++) FACT*=i; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<int> init; if(argc>9){ ifstream f(argv[9]); int x; while(f>>x) init.push_back(x-1); }
  auto U01=[&]{ return (R()>>11)*0x1.0p-53; };
  vector<u64> ms,md; vector<double> pr,pd; u64 gb=~0ull; long steps=0,cycles=0,found=0,chg=0,rej=0;
  while(el()<Tm){ vector<int> w=init; if(w.empty()) while((int)w.size()<L){ int p[N]; for(int i=0;i<N;i++)p[i]=i; shuffle(p,p+N,R); for(int i=0;i<N&&(int)w.size()<L;i++) w.push_back(p[i]); }
    while((int)w.size()>L) w.erase(w.begin()+R()%w.size());
    u64 last=exact(w),cb=last; vector<int> cbw=w; bool dirty=true; double zd=0;
    for(long s=0;s<cyc;s++){ if(s%64==0&&el()>Tm) break; double te=Th*pow(Tl/Th,(double)s/cyc); bool big=last>>22; int d;
      if(AL>0&&!big){ if(dirty){ retraits<u32>(w,md); pd.resize(L); zd=0; for(int i=0;i<L;i++) zd+=pd[i]=pow(1.0+md[i],-AL); dirty=false; } double u=zd*U01(); d=0; while(d<L-1&&(u-=pd[d])>=0) d++; } else d=R()%L;
      vector<int> v=w; v.erase(v.begin()+d); if(big) insertions<u64>(v,ms); else insertions<u32>(v,ms); steps++;
      double mn=1e9; int Q=ms.size(); pr.resize(Q); for(int i=0;i<Q;i++){ pr[i]=log(1.0+ms[i]); mn=min(mn,pr[i]); }
      double z=0; for(int i=0;i<Q;i++){ double q=(pr[i]-mn)/te; pr[i]=q>30?0:exp(-q); z+=pr[i]; }
      double u=z*U01(); int k=0; while(k<Q-1&&(u-=pr[k])>=0) k++; while(pr[k]==0) k--;
      v.insert(v.begin()+k/N,k%N); if(v==w) continue; u64 e=ms[k]; if(N>=13&&!big&&exact(v)!=e){ rej++; continue; }
      w.swap(v); last=e; dirty=true; chg++; if(e<cb){ cb=e; cbw=w; } if(e==0) break; }
    cycles++; if(exact(cbw)!=cb){ printf("ERREUR comptage\n"); fflush(stdout); continue; } gb=min(gb,cb); if(cb==0) found++;
    printf("%.0fs cycle=%ld pas=%ld changes=%ld rejets=%ld manquantes=%llu record=%llu trouves=%ld :",el(),cycles,steps,chg,rej,(unsigned long long)cb,(unsigned long long)gb,found); for(int x:cbw) printf(" %d",x+1); printf("\n"); fflush(stdout);
    if(cb<=200){ ofstream o(out+"/n"+to_string(N)+"_L"+to_string(L)+"_m"+to_string(cb)+"_g"+to_string(seed)+"_c"+to_string(cycles)+".txt"); for(size_t i=0;i<cbw.size();i++) o<<(i?" ":"")<<cbw[i]+1; o<<"\n"; } } }
