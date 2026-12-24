// extend n k file maxpairs seed: file holds pairs (T,S) on n-1 leaves with E<=0 at (n-1,k), n-1=3k+2.
// Adds the new leaf at every pair of edges (one in T, one in S), then improves r=E/sum|W| by single SPR steps in S.
#include "lib.h"
#include <fstream>
#include <iostream>
static Tree ins(const Tree&t0,int v0,int w0){int n=t0.n+1;Tree t;t.n=n;memset(t.nb,-1,sizeof t.nb);auto f=[&](int v){return v<n-1?v:v+1;};
  for(int v=0;v<2*(n-1)-2;v++)for(int i=0;i<t0.deg(v);i++)t.nb[f(v)][i]=f(t0.nb[v][i]);int c=2*n-3,v=f(v0),w=f(w0);t.rep(v,w,c);t.rep(w,v,c);t.nb[c][0]=v;t.nb[c][1]=w;t.nb[c][2]=n-1;t.nb[n-1][0]=c;return t;}
static std::vector<Tree> all(const Tree&t){std::vector<Tree>o;for(int v=0;v<2*t.n-2;v++)for(int i=0;i<t.deg(v);i++)if(t.nb[v][i]<v)o.push_back(ins(t,v,t.nb[v][i]));return o;}
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]);std::ifstream f(a[3]);size_t mx=atol(a[4]);std::mt19937 rng(atoi(a[5]));std::vector<std::pair<std::string,std::string>>P;std::string x,y;while(f>>x>>y)P.push_back({x,y});std::shuffle(P.begin(),P.end(),rng);size_t tot=P.size();if(P.size()>mx)P.resize(mx);
  long ev=0,bad=0;double br=9;i64 be=1ll<<60;std::string bs,es;
  auto look=[&](const Eng&E,const Tree&T,const Tree&S){i64 e,g;E.eval(S,e,g);ev++;double r=(double)e/(e+2*g);if(e<=0&&bad++<3)printf("HIT n=%d k=%d E=%ld T=%s S=%s\n",n,k,e,nwk(T).c_str(),nwk(S).c_str());
    if(r<br){br=r;bs=std::to_string(e)+" "+nwk(T)+" "+nwk(S);}if(e<be){be=e;es=nwk(T)+" "+nwk(S);}return r;};
  for(auto&p:P){Tree T0=parse(p.first,n-1),S0=parse(p.second,n-1);auto A=all(T0),B=all(S0);double r1=9;Tree T1=A[0],S1=B[0];
    for(auto&T:A){Eng E(T,k);u64 h=thash(T);for(auto&S:B){if(thash(S)==h)continue;double r=look(E,T,S);if(r<r1){r1=r;T1=T;S1=S;}}}
    Eng E(T1,k);u64 h=thash(T1);for(bool go=true;go;){go=false;Tree nx=S1;for(auto&m:moves(S1)){Tree S=applyMove(S1,m);if(thash(S)==h)continue;double r=look(E,T1,S);if(r<r1-1e-12){r1=r;nx=S;go=true;}}S1=nx;}}
  printf("RESULT n=%d k=%d pairs=%zu/%zu evals=%ld E<=0: %ld min r=%.6f E=%s\n   min E=%ld %s\n",n,k,P.size(),tot,ev,bad,br,bs.c_str(),be,es.c_str());
}
