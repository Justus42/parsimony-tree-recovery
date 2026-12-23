#include "lib.h"
#include <chrono>
// slow reference: Sankoff, all 2^n colourings
int sank(const Tree&t,int v,int from,u32 x,int c){ if(v<t.n)return (int)(x>>v&1)==c?0:99; int s=0;for(int i=0;i<3;i++){int w=t.nb[v][i];if(w!=from)s+=std::min(sank(t,w,v,x,c),1+sank(t,w,v,x,1-c));}return s;}
int len(const Tree&t,u32 x){int r=t.nb[0][0],c=x&1;return std::min(sank(t,r,0,x,c),1+sank(t,r,0,x,1-c));}
int main(){std::mt19937 rng(5);
  for(int n=5;n<=20;n++)printf("%d:%zu ",n,shapes(n).size());puts("");
  for(int it=0;it<40;it++){int n=10+rng()%3,k=2+rng()%3;Tree T=randomTree(n,rng),S=randomTree(n,rng);i64 e=0,ng=0,N=0,sq0=0;for(u32 x=0;x<(1u<<n);x++)if(len(T,x)==k){N++;int d=len(S,x)-k;e+=d;sq0+=d*d;if(d<0)ng-=d;}
    Eng E(T,k);i64 e2,g2,e3,sq;E.eval(S,e2,g2);E.eval2(S,e3,sq);if(e3!=e2||sq!=sq0){puts("BADSQ");return 1;}if(e!=e2||ng!=g2||N!=E.Nk()){printf("BAD %d %d\n",n,k);return 1;}
    auto mv=moves(S);std::vector<i64>o;E.scan(S,o,mv.size());for(size_t i=0;i<mv.size();i++){Tree U=applyMove(S,mv[i]);i64 a,b;E.eval(U,a,b);if(a!=o[i]){printf("BADSCAN %zu %ld %ld\n",i,a,o[i]);return 1;}}
    if(thash(parse(nwk(S),n))!=thash(S)){puts("BADPARSE");return 1;}}
  puts("ok");
  for(int n:{18,21,24}){Tree T=randomTree(n,rng),S=randomTree(n,rng);auto t0=std::chrono::steady_clock::now();Eng E(T,(n-3)/3);auto t1=std::chrono::steady_clock::now();auto mv=moves(S);std::vector<i64>o;int R=n==24?3:30;for(int i=0;i<R;i++)E.scan(S,o,mv.size());auto t2=std::chrono::steady_clock::now();i64 a,b;E.eval(S,a,b);auto t3=std::chrono::steady_clock::now();
    auto ms=[](auto d){return std::chrono::duration<double,std::milli>(d).count();};
    printf("n=%d Nk=%ld setup %.2f ms, scan %.3f ms for %zu moves, eval %.3f ms  E/Nk=%.4f neg=%ld\n",n,E.Nk(),ms(t1-t0),ms(t2-t1)/R,mv.size(),ms(t3-t2),(double)a/E.Nk(),b);}
}
