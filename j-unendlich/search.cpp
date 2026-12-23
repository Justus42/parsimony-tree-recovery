// Simulated annealing for the largest 3*Lambda(T°,S°)/Lambda(T,S); cherry {n-2,n-1} of T.
// usage: search n seconds seed mode   (mode 0: S does not have the cherry, 1: any S).  Prints Lambda/2 and 3*Lambda°/2.
#include "jinf.h"
// ann n secs seed mode(0: cherry only in T, 1: any cherry)
mt19937_64 rng; static double U(){return (rng()>>11)*0x1p-53;}
Tr rnd(int n){Tr t;t.n=n;t.root=1;t.par[1]=-1;int nx=n; for(int l=2;l<n;l++){vector<int>E;E.push_back(t.root); for(int v=1;v<l;v++)if(v!=t.root)E.push_back(v);for(int v=n;v<nx;v++)if(v!=t.root)E.push_back(v); ins(t,l,nx++,E[rng()%E.size()]);} return t;}
void spr(Tr&t){int N=2*t.n-2; for(;;){int v=1+rng()%(N-1); if(v==t.root)continue; if(t.par[v]<0)continue; int p=cut(t,v); // choose target
  int e; do{e=1+rng()%(N-1);}while(e==p||under(t,e,v)); 
  if(U()<0.5){ // local: neighbor edge
   int s=e; (void)s;}
  ins(t,v,p,e); return;}}
void swp(Tr&t){int a=1+rng()%(t.n-1),b=1+rng()%(t.n-1); if(a==b)return; int pa=t.par[a],pb=t.par[b]; if(pa==pb)return; int ia=t.c[pa][1]==a,ib=t.c[pb][1]==b; t.c[pa][ia]=b;t.c[pb][ib]=a;t.par[a]=pb;t.par[b]=pa;}
void nni(Tr&t){int v; do v=t.n+rng()%(t.n-2); while(v==t.root); int p=t.par[v]; int s=t.c[p][t.c[p][0]==v]; int k=rng()&1; int x=t.c[v][k]; t.c[v][k]=s;t.par[s]=v; t.c[p][t.c[p][0]==v]=x; t.par[x]=p;}
int main(int c,char**v){int n=atoi(v[1]);double secs=atof(v[2]);int seed=atoi(v[3]);int mode=atoi(v[4]);rng.seed(seed);
 Ev e,e0;e.init(n);e0.init(n-2); int mp[64],mp0[64];for(int i=0;i<64;i++)mp[i]=i;
 for(int i=0;i<64;i++)mp0[i]=i<n-2?i:-1;
 int I=n-2,J=n-1; auto cherry=[&](const Tr&t){return t.par[I]==t.par[J];};
 auto eval=[&](const Tr&T,const Tr&S,ll&L,ll&L0){L=Lam(lam(T,S,e,mp),n);Tr T0=T,S0=S;
   // fix cherry containing root issue: cut handles root
   cut(T0,J);cut(T0,I);cut(S0,J);cut(S0,I); L0=Lam(lam(T0,S0,e0,mp0),n-2); if(L==0&&L0==0)return -9.0; double M=max(1.0,(double)L); return L<=0? 5.0+(3.0*L0-L)/1e3 : 3.0*L0/M;};
 double best=-1e9;ll ev=0; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double per=max(3.0,secs/ (n<=14?12:6)); while(el()<secs){Tr T,S; do{T=rnd(n);S=rnd(n);if(T.par[J]!=T.par[I]){int p=cut(T,J);ins(T,J,p,I);} if(U()<0.7){S=T;for(int k=1+rng()%4;k--;)spr(S);}}while(mode==0&&cherry(S));
  ll L,L0;double cur=eval(T,S,L,L0),rb=cur;double s0=el();Tr bT=T,bS=S; ll bl=L,bl0=L0;
  while(1){double f=(el()-s0)/per; if(f>=1)break; double temp=0.05*pow(0.004,f);
   for(int it=0;it<20;it++){Tr A=T,B=S; int k=1+(U()<0.3); while(k--){double u=U(); 
      if(u<0.25)spr(B);else if(u<0.4)swp(B);else if(u<0.6)nni(B);else if(u<0.75)spr(A);else if(u<0.9)nni(A);else {swp(A);}}
     if(A.par[I]!=A.par[J]){ if(U()<0.5){int p=cut(A,J);ins(A,J,p,I);}else{int p=cut(A,I);ins(A,I,p,J);} }
     if(mode==0&&cherry(B))continue; double x=eval(A,B,L,L0);ev++; if(x>=cur||U()<exp((x-cur)/temp)){cur=x;T=A;S=B;if(x>rb){rb=x;bT=A;bS=B;bl=L;bl0=L0;}}}}
  if(rb>best){best=rb;printf("n=%d r=%.5f luft=%.5f L=%lld 3L0=%lld ev=%lld\n T=%s\n S=%s\n",n,rb,1-rb,bl,3*bl0,ev,bT.str().c_str(),bS.str().c_str());fflush(stdout);}
 }
 printf("END n=%d mode=%d best luft=%.5f ev=%lld\n",n,mode,1-best,ev);}
