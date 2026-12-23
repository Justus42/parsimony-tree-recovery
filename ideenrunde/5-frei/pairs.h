// Exact, bit-sliced evaluation of D_k(T,S) = sum over characters x with l(x,T)=k of (l(x,S)-k).
// A pair is stored as two trees on m blocks (common subtrees) plus block sizes.  Values are halved
// (colour of the first leaf is fixed), so the true D_k is twice the returned number.
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long u64; typedef long long ll;
struct Tree{ int m; int nb[64][3]; };            // leaves 0..m-1 use nb[.][0]; internal nodes m..2m-3
static inline int slot(const Tree&t,int v,int w){for(int s=0;s<3;s++)if(t.nb[v][s]==w)return s;abort();}
static Tree star3(){Tree t;t.m=3;memset(t.nb,-1,sizeof t.nb);for(int i=0;i<3;i++){t.nb[i][0]=3;t.nb[3][i]=i;}return t;}
struct Raw{ int L; vector<array<int,3>> nb; vector<char> alive; };
// generic representation used for editing: nodes with labels
struct GT{ // rooted at leaf 0: left/right children, label for leaves
  vector<int> l,r,p,lab; int top; // top = node adjacent to leaf 0 (root of rest)
};
static void nest(const Tree&t,int v,int from,string&s){ if(v<t.m){s+=to_string(v);return;}
  s+='(';bool f=1;for(int k=0;k<3;k++)if(t.nb[v][k]!=from){if(!f)s+=',';f=0;nest(t,t.nb[v][k],v,s);}s+=')';}
static string str(const Tree&t){string s="(0,";nest(t,t.nb[0][0],0,s);return s+")";}
static Tree addleaf(const Tree&t,int a,int sa){ // subdivide edge at slot sa of node a, new leaf label m
  int m=t.m,b=t.nb[a][sa];Tree r;r.m=m+1;memset(r.nb,-1,sizeof r.nb);
  auto f=[&](int v){return v<0?v:(v<m?v:v+1);};
  for(int v=0;v<2*m-2;v++)for(int k=0;k<3;k++)r.nb[f(v)][k]=f(t.nb[v][k]);
  int c=2*m-1; a=f(a);b=f(b);int sb=slot(r,b,a);
  r.nb[a][sa]=c;r.nb[b][sb]=c;r.nb[c][0]=a;r.nb[c][1]=b;r.nb[c][2]=m;r.nb[m][0]=c;return r;}
static vector<pair<int,int>> edges(const Tree&t){vector<pair<int,int>>e;for(int v=0;v<2*t.m-2;v++)for(int k=0;k<(v<t.m?1:3);k++)if(v<t.nb[v][k])e.push_back({v,k});return e;}
static Tree delleaf(const Tree&t,int j){ // remove leaf j, labels > j shift down
  Tree u=t;int m=t.m,c=u.nb[j][0];int x=-1,y=-1;for(int k=0;k<3;k++)if(u.nb[c][k]!=j){if(x<0)x=u.nb[c][k];else y=u.nb[c][k];}
  u.nb[x][slot(u,x,c)]=y;u.nb[y][slot(u,y,c)]=x;
  auto f=[&](int v)->int{if(v<0)return v;int w=v;if(v>c)w--;if(v>j)w--;return w;};
  Tree r;r.m=m-1;memset(r.nb,-1,sizeof r.nb);
  for(int v=0;v<2*m-2;v++)if(v!=j&&v!=c)for(int k=0;k<3;k++)r.nb[f(v)][k]=f(u.nb[v][k]);return r;}
static u64 splits(const Tree&t,int v,int from,vector<u64>&o){if(v<t.m)return 1ull<<v;u64 s=0;for(int k=0;k<3;k++)if(t.nb[v][k]!=from)s|=splits(t,t.nb[v][k],v,o);o.push_back(s);return s;}
static vector<u64> sp(const Tree&t){vector<u64>o;splits(t,t.nb[0][0],0,o);sort(o.begin(),o.end());return o;}
static bool same(const Tree&a,const Tree&b){return sp(a)==sp(b);}
// contract common cherries
static bool reduce1(Tree&T,Tree&S,vector<int>&d){int m=T.m;if(m<=3)return false;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]&&S.nb[i][0]==S.nb[j][0]){T=delleaf(T,j);S=delleaf(S,j);d[i]+=d[j];d.erase(d.begin()+j);return true;}
  return false;}
static void reduceAll(Tree&T,Tree&S,vector<int>&d){while(reduce1(T,S,d));}
struct Eval{ int n;size_t W;vector<vector<u64>> leaf; // leaf bit patterns, leaf 0 constant
  typedef vector<u64> V; vector<V> A,B; V ca[6],cs[6],ct[6];
  Eval(int n):n(n){int b=n-1;W=b>6?(1ull<<(b-6)):1;leaf.assign(n,V(W,0));static const u64 M[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
    for(int i=0;i<b;i++)for(size_t w=0;w<W;w++)leaf[i+1][w]=i<6?M[i]:((w>>(i-6))&1?~0ull:0);
    A.assign(130,V(W));B.assign(130,V(W));for(int i=0;i<6;i++){ca[i].assign(W,0);cs[i].assign(W,0);ct[i].assign(W,0);}}
  void clr(V*c){for(int i=0;i<5;i++)fill(c[i].begin(),c[i].end(),0);}
  inline void comb(int o,int x,int y,V*c){u64*a=A[o].data(),*b=B[o].data();const u64*a1=A[x].data(),*b1=B[x].data(),*a2=A[y].data(),*b2=B[y].data();
    u64*c0=c[0].data(),*c1=c[1].data(),*c2=c[2].data(),*c3=c[3].data(),*c4=c[4].data();
    for(size_t w=0;w<W;w++){u64 ia=a1[w]&a2[w],ib=b1[w]&b2[w],e=~(ia|ib);a[w]=ia|e;b[w]=ib|e;
      u64 k=e,t;t=c0[w]&k;c0[w]^=k;k=t;t=c1[w]&k;c1[w]^=k;k=t;t=c2[w]&k;c2[w]^=k;k=t;t=c3[w]&k;c3[w]^=k;k=t;c4[w]^=k;}}
  int rec(const Tree&t,int v,int from,int&nx,V*c){if(v<t.m)return v;int x=-1,y=-1;for(int k=0;k<3;k++)if(t.nb[v][k]!=from){int q=rec(t,t.nb[v][k],v,nx,c);if(x<0)x=q;else y=q;}int o=nx++;comb(o,x,y,c);return o;}
  vector<ll> D; vector<ll> cnt;
  void blocks(const vector<int>&d){clr(ca);int m=d.size(),p=0;for(int i=0;i<m;i++){for(int q=0;q<d[i];q++,p++){if(q==0){A[i]=leaf[p];for(size_t w=0;w<W;w++)B[i][w]=~leaf[p][w];}
        else{A[129]=leaf[p];for(size_t w=0;w<W;w++)B[129][w]=~leaf[p][w];comb(128,i,129,ca);A[i]=A[128];B[i]=B[128];}}}}
  void run(const Tree&t,V*c){for(int i=0;i<5;i++)c[i]=ca[i];int nx=t.m;int r=rec(t,t.nb[0][0],0,nx,c);comb(nx,r,0,c);}
  // D_k for a single k (half of the true value)
  ll gap(int k){ll tot=0;u64 full=(n-1)>=6?~0ull:((1ull<<(1<<(n-1)))-1);
    for(size_t w=0;w<W;w++){u64 q=full;for(int i=0;i<5;i++)q&=(k>>i&1)?ct[i][w]:~ct[i][w];if(!q)continue;
      for(int i=0;i<5;i++)tot+=(ll)__builtin_popcountll(q&cs[i][w])<<i;tot-=(ll)k*__builtin_popcountll(q);}return tot;}
  ll one(const Tree&T,const Tree&S,const vector<int>&d,int k){blocks(d);run(T,ct);run(S,cs);return gap(k);}
};
static string canon(const Tree&t){ // unlabelled shape
  function<string(int,int)> f=[&](int v,int from)->string{if(v<t.m)return "o";vector<string>c;for(int k=0;k<3;k++)if(t.nb[v][k]!=from)c.push_back(f(t.nb[v][k],v));sort(c.begin(),c.end());return "("+c[0]+c[1]+")";};
  string best;for(int v=0;v<t.m;v++){string s=f(t.nb[v][0],v);if(best.empty()||s<best)best=s;}return best;}
static vector<Tree> shapes(int m){vector<Tree>c={star3()};for(int q=3;q<m;q++){map<string,Tree>mp;for(auto&t:c)for(auto e:edges(t)){Tree r=addleaf(t,e.first,e.second);mp.emplace(canon(r),r);}c.clear();for(auto&x:mp)c.push_back(x.second);}return c;}
static vector<Tree> allTrees(int m){vector<Tree>c={star3()};for(int q=3;q<m;q++){vector<Tree>d;for(auto&t:c)for(auto e:edges(t))d.push_back(addleaf(t,e.first,e.second));c.swap(d);}return c;}
static Tree randTree(int m,mt19937_64&g){Tree t=star3();while(t.m<m){auto e=edges(t);auto x=e[g()%e.size()];t=addleaf(t,x.first,x.second);}return t;}
