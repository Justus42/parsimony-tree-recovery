// Is there always a place within two leaves?  Anneals (T,S) for a fixed colouring x with s = k, t = k-1 (the only case that is not automatic) and
// minimises the number of colourings within two leaves of x that cross level k.  0 would refute the pair flow.   Usage: ohne_ziel n k seed seconds
#include <bits/stdc++.h>
using namespace std; int n; struct TT{vector<array<int,2>> c; vector<int> par; int root;}; mt19937 g;
static int R(int m){return g()%m;}
static TT rnd(){TT t;int N=2*n-1;t.c.assign(N,{-1,-1});t.par.assign(N,-1);vector<int>a(n);iota(a.begin(),a.end(),0);int nx=n;while(a.size()>1){int i=R(a.size());int x=a[i];a[i]=a.back();a.pop_back();int j=R(a.size());t.c[nx]={x,a[j]};t.par[x]=t.par[a[j]]=nx;a[j]=nx++;}t.root=a[0];return t;}
static int ev(const TT&t,unsigned x,int v,int&L){if(v<n)return 1+(x>>v&1);int a=ev(t,x,t.c[v][0],L),b=ev(t,x,t.c[v][1],L);if(a&b)return a&b;L++;return 3;}
static int cost(const TT&t,unsigned x){int L=0;ev(t,x,t.root,L);return L;}
static bool anc(const TT&t,int a,int b){for(;b>=0;b=t.par[b])if(a==b)return true;return false;}
static void mut(TT&t){ // swap two subtrees
  for(;;){int a=R(2*n-1),b=R(2*n-1);if(a==t.root||b==t.root||a==b||anc(t,a,b)||anc(t,b,a))continue;int p=t.par[a],q=t.par[b];if(p==q)continue;int&u=t.c[p][0]==a?t.c[p][0]:t.c[p][1];int&v=t.c[q][0]==b?t.c[q][0]:t.c[q][1];swap(u,v);t.par[a]=q;t.par[b]=p;return;}}
static string str(const TT&t,int v){return v<n?to_string(v):"("+str(t,t.c[v][0])+","+str(t,t.c[v][1])+")";}

int main(int c,char**a){n=atoi(a[1]);int k=atoi(a[2]);g.seed(atoi(a[3]));double secs=atof(a[4]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int best=1e9;string w;long runs=0;
 // x with s=k,t=k-1; energy = number of colourings within two leaves that cross k
 vector<unsigned> M;for(int i=0;i<n;i++){M.push_back(1u<<i);for(int j=0;j<i;j++)M.push_back(1u<<i|1u<<j);}
 while(el()<secs){runs++;unsigned x=(1u<<(n/2-R(3)))-1;TT S=rnd(),T=rnd();vector<int> vs(M.size()),vt(M.size()),nw(M.size());
  auto fill=[&](const TT&U,vector<int>&v){for(size_t i=0;i<M.size();i++)v[i]=cost(U,x^M[i]);return cost(U,x);};int s=fill(S,vs),t=fill(T,vt);
  auto en=[&](int t,int s,const vector<int>&vt,const vector<int>&vs){int e=30*abs(s-k)+30*abs(t-(k-1));for(size_t i=0;i<M.size();i++)e+=((vt[i]-t+k-1)<=k)!=((vs[i]-s+k)<=k)?(i<0?1:1):0;return e;};
  int e=en(t,s,vt,vs),IT=60000;for(int it=0;it<IT&&el()<secs&&e;it++){bool z=R(2);TT U=z?S:T;mut(U);if(R(4)==0)mut(U);int q=fill(U,nw),f=z?en(t,q,vt,nw):en(q,s,nw,vs);double Z=5.0*pow(1-it/(double)IT,2)+.25;if(f<=e||exp((e-f)/Z)>R(1000000)/1e6){e=f;if(z){S=U;vs=nw;s=q;}else{T=U;vt=nw;t=q;}if(e<best){best=e;w="x="+to_string(x)+" T="+str(T,T.root)+" S="+str(S,S.root);}}}
  if(!e){printf("FOUND n=%d k=%d t=%d s=%d %s\n",n,k,t,s,w.c_str());return 0;}}
 printf("n=%d k=%d runs %ld fewest partners %d\n",n,k,runs,best);}
