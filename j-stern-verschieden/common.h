#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long U; typedef long long ll; typedef __int128 LL;
const int MN=24;
struct Tr{int n; int nb[2*MN][3]; // leaves: nb[v][0] only
  void link(int a,int ia,int b,int ib){nb[a][ia]=b;nb[b][ib]=a;}
  int idx(int v,int w)const{for(int i=0;i<3;i++)if(nb[v][i]==w)return i;abort();}
};
struct Eng{int n;size_t W;vector<vector<__m512i>>lp,P,M;vector<vector<__m512i>>mk;vector<ll>cnt;int K;
  void init(int n_){n=n_;int bits=max(9,n-1);W=(size_t(1)<<bits)/512;lp.assign(n,vector<__m512i>(W));P.assign(2*n,vector<__m512i>(W));M=P;
    vector<U>b(W*8);static const U pat[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
    for(int v=0;v<n;v++){for(size_t i=0;i<W*8;i++)b[i]=v==0?~0ull:v<=6?pat[v-1]:((i>>(v-7))&1?~0ull:0);memcpy(lp[v].data(),b.data(),W*64);}
    for(int v=0;v<n;v++){P[v]=lp[v];for(size_t i=0;i<W;i++)M[v][i]=~lp[v][i];}}
  int post(const Tr&t,int(*o)[3]){int st[2*MN][2],sp=0,m=0;int ord[2*MN][3];int r=t.nb[0][0];st[sp][0]=r;st[sp++][1]=0;
    while(sp){auto[v,p]=st[--sp];if(v<n)continue;int c[2],q=0;for(int i=0;i<3;i++)if(t.nb[v][i]!=p)c[q++]=t.nb[v][i];ord[m][0]=v;ord[m][1]=c[0];ord[m++][2]=c[1];st[sp][0]=c[0];st[sp++][1]=v;st[sp][0]=c[1];st[sp++][1]=v;}
    for(int i=0;i<m;i++)for(int j=0;j<3;j++)o[i][j]=ord[m-1-i][j];return m;}
  // set T: masks t==k
  void setT(const Tr&t){int o[2*MN][3];int m=post(t,o);K=n/2;mk.assign(K+1,vector<__m512i>(W));cnt.assign(K+1,0);int r=t.nb[0][0];
    int valid=n-1<9; __m512i tail=_mm512_set1_epi64(-1);if(valid){alignas(64)U x[8];for(int i=0;i<8;i++)x[i]=0;for(int i=0;i<(1<<(n-1));i++)x[i>>6]|=1ull<<(i&63);tail=_mm512_load_si512(x);}
    for(size_t i=0;i<W;i++){__m512i pl[5];for(auto&x:pl)x=_mm512_setzero_si512();auto add=[&](__m512i a){for(int b=0;b<5;b++){__m512i x=pl[b]&a;pl[b]^=a;a=x;}};
      for(int j=0;j<m;j++){auto p1=P[o[j][1]][i],m1=M[o[j][1]][i],p2=P[o[j][2]][i],m2=M[o[j][2]][i];auto c=(p1&m2)|(m1&p2);P[o[j][0]][i]=_mm512_andnot_si512(c,p1|p2);M[o[j][0]][i]=_mm512_andnot_si512(c,m1|m2);add(c);}
      add(M[r][i]); // leaf0 = +
      for(int k=0;k<=K;k++){auto a=tail;for(int b=0;b<5;b++)a&=((k>>b)&1)?pl[b]:~pl[b];mk[k][i]=a;cnt[k]+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(a));}}}
  // D_k for k in list  (sum over all 2^n colourings)
  void D(const Tr&s,ll*d){int o[2*MN][3];int m=post(s,o);int r=s.nb[0][0];__m512i ac[MN];for(int k=0;k<=K;k++)ac[k]=_mm512_setzero_si512();
    for(size_t i=0;i<W;i++){__m512i cs[MN];
      for(int j=0;j<m;j++){auto p1=P[o[j][1]][i],m1=M[o[j][1]][i],p2=P[o[j][2]][i],m2=M[o[j][2]][i];auto c=(p1&m2)|(m1&p2);P[o[j][0]][i]=_mm512_andnot_si512(c,p1|p2);M[o[j][0]][i]=_mm512_andnot_si512(c,m1|m2);cs[j]=c;}
      cs[m]=M[r][i];
      for(int k=1;k<=K;k++){auto mm=mk[k][i];for(int j=0;j<=m;j++)ac[k]=_mm512_add_epi64(ac[k],_mm512_popcnt_epi64(cs[j]&mm));}}
    d[0]=0;for(int k=1;k<=K;k++)d[k]=2*(_mm512_reduce_add_epi64(ac[k])-k*cnt[k]);}
};
inline U mix(U x){x^=x>>31;x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;x^=x>>32;return x;}
struct Dir{map<pair<int,int>,pair<U,unsigned>>h;const Tr*t; // (from,to): subtree at 'to' away from 'from'
  pair<U,unsigned> get(int f,int v){auto it=h.find({f,v});if(it!=h.end())return it->second;pair<U,unsigned>r;if(v<t->n)r={mix(v+77),1u<<v};else{U a=0;unsigned m=0;U pr=1;for(int i=0;i<3;i++)if(t->nb[v][i]!=f){auto q=get(v,t->nb[v][i]);a+=mix(q.first^0x55);pr*=(q.first|1);m|=q.second;}r={mix(a^mix(pr)),m};}h[{f,v}]=r;return r;}
  Dir(const Tr&x):t(&x){for(int v=0;v<2*x.n-2;v++)for(int i=0;i<(v<x.n?1:3);i++)get(v,x.nb[v][i]);}
};
inline Tr parse(const string&s){int n=0;for(size_t i=0;i<s.size();i++)if(isdigit(s[i])&&(i==0||!isdigit(s[i-1])))n++;Tr t;t.n=n;memset(t.nb,-1,sizeof t.nb);int nx=n;size_t p=0;
  function<int()>rd=[&]()->int{if(s[p]=='('){p++;int a=rd();p++;int b=rd();p++;int v=nx++;t.nb[v][0]=a;t.nb[v][1]=b;t.nb[a][a<n?0:2]=v;t.nb[b][b<n?0:2]=v;return v;}int x=0;while(p<s.size()&&isdigit(s[p]))x=10*x+s[p++]-'0';return x;};
  int r=rd(); // root node degree 2 -> suppress
  int a=t.nb[r][0],b=t.nb[r][1];t.nb[a][a<n?0:2]=b;t.nb[b][b<n?0:2]=a;
  // r = nx-1 = 2n-2, removed
  return t;}
inline string str(const Tr&t){function<string(int,int)>f=[&](int v,int p)->string{if(v<t.n)return to_string(v);string s="(";int q=0;for(int i=0;i<3;i++)if(t.nb[v][i]!=p){if(q++)s+=",";s+=f(t.nb[v][i],v);}return s+")";};return "(0,"+f(t.nb[0][0],0)+")";}
inline Tr rnd(int n,mt19937_64&r,bool cat=false){Tr t;t.n=n;memset(t.nb,-1,sizeof t.nb);vector<int>pm(n);iota(pm.begin(),pm.end(),0);shuffle(pm.begin(),pm.end(),r);
  int c=n;t.nb[c][0]=pm[0];t.nb[c][1]=pm[1];t.nb[c][2]=pm[2];for(int i=0;i<3;i++)t.nb[pm[i]][0]=c;
  for(int i=3;i<n;i++){vector<pair<int,int>>e;for(int v=0;v<2*n-2;v++)if(t.nb[v][0]>=0)for(int j=0;j<(v<n?1:3);j++)if(t.nb[v][j]>v)e.push_back({v,t.nb[v][j]});auto[a,b]=e[r()%e.size()];int v=n+i-2;int ia=t.idx(a,b),ib=t.idx(b,a);t.nb[v][0]=a;t.nb[v][1]=b;t.nb[v][2]=pm[i];t.nb[a][ia]=v;t.nb[b][ib]=v;t.nb[pm[i]][0]=v;}
  return t;}
// detach subtree x from its neighbour p (p internal): returns merged edge
inline pair<int,int> detach(Tr&t,int p,int x){int o[2],q=0;for(int i=0;i<3;i++)if(t.nb[p][i]!=x)o[q++]=t.nb[p][i];int a=o[0],b=o[1];int ia=t.idx(a,p),ib=t.idx(b,p);t.nb[a][ia]=b;t.nb[b][ib]=a;return {a,b};}
inline void attach(Tr&t,int p,int x,int a,int b){int ia=t.idx(a,b),ib=t.idx(b,a);t.nb[a][ia]=p;t.nb[b][ib]=p;t.nb[p][0]=a;t.nb[p][1]=b;t.nb[p][2]=x;}
inline bool sprrnd(Tr&t,mt19937_64&r){int n=t.n;for(int tr=0;tr<50;tr++){int p=n+r()%(n-2);int x=t.nb[p][r()%3];Tr s=t;auto[a,b]=detach(s,p,x);
    // edges in component of a
    vector<pair<int,int>>e;function<void(int,int)>f=[&](int v,int pr){for(int i=0;i<(v<n?1:3);i++)if(s.nb[v][i]!=pr&&s.nb[v][i]>=0){e.push_back({v,s.nb[v][i]});f(s.nb[v][i],v);}};
    f(a,b);f(b,a);e.push_back({a,b});if(e.size()<2)continue;auto[c,d]=e[r()%e.size()];if((c==a&&d==b)||(c==b&&d==a))continue;attach(s,p,x,c,d);t=s;return true;}return false;}
inline void swaplv(Tr&t,int a,int b){int pa=t.nb[a][0],pb=t.nb[b][0];if(pa==pb)return;int ia=t.idx(pa,a),ib=t.idx(pb,b);t.nb[pa][ia]=b;t.nb[pb][ib]=a;t.nb[a][0]=pb;t.nb[b][0]=pa;}
struct Range{vector<array<int,2>>ka;vector<vector<ll>>co;int K;
  Range(int n,int kmax,int extra=0){K=n/2;for(int k=1;k<=kmax;k++){int a0=max(0,(3*k+3-n+1)/2);for(int a=a0;a<=a0+extra;a++){ka.push_back({k,a});vector<ll>c(K+1,0);LL b=1;for(int i=0;i<=k&&i<=a;i++){if(k-i<=K)c[k-i]=(ll)b;b=b*(a-i)*2/(i+1);if(b>((LL)1<<62))b=0;}co.push_back(c);}}}
  LL val(int i,const ll*d)const{LL s=0;for(int k=1;k<=K;k++)s+=(LL)co[i][k]*d[k];return s;}
};
