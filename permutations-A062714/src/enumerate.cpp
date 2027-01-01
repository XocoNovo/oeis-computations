// Enumeration complete, une permutation a la fois (parcours en profondeur, sans regroupement). g++ -O3 -fopenmp
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std; int n,L; static int nx[256][16];
static void rec(int p,int left,uint64_t&ok,uint64_t&ko){ // p=L+1 : deja absente
  if(!left){ if(p<=L) ok++; else ko++; return; }
  for(int m=left;m;m&=m-1) { int c=__builtin_ctz(m); rec(nx[p][c],left&(left-1)?left^(1<<c):0,ok,ko); } }
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); sscanf(v[2],"%d",&n); vector<int>w; int x; while(fscanf(f,"%d",&x)==1) w.push_back(x-1); L=w.size();
  for(int a=0;a<n;a++) nx[L][a]=nx[L+1][a]=L+1; for(int p=L-1;p>=0;p--){ for(int a=0;a<n;a++) nx[p][a]=nx[p+1][a]; nx[p][w[p]]=p+1; }
  uint64_t ok=0,ko=0;
#pragma omp parallel for collapse(2) schedule(dynamic) reduction(+:ok,ko)
  for(int a=0;a<n;a++) for(int b=0;b<n;b++) if(a!=b){ uint64_t o=0,k=0; rec(nx[nx[0][a]][b],((1<<n)-1)^(1<<a)^(1<<b),o,k); ok+=o; ko+=k; }
  printf("L=%d n=%d presentes=%llu absentes=%llu\n",L,n,(unsigned long long)ok,(unsigned long long)ko); }
