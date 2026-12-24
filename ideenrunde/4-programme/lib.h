// Exact, bit-parallel evaluation of E(T,S) = sum over characters x with l(x,T)=k of l(x,S)-k.
// Fitch sets on AVX-512 vectors. Leaf 0 has colour 0 throughout (colour swap), so all sums are half sums;
// results are doubled before they are reported.  Needs 10 <= n <= 26.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <random>
#include <functional>
#include <unordered_set>
#include <unordered_map>
#include <map>
#include <set>
typedef uint64_t u64; typedef int64_t i64; typedef uint32_t u32; typedef __m512i Z;
const int MAXN=26;
inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}

struct Tree{ // leaves 0..n-1 (one neighbour in slot 0), inner nodes n..2n-3
  int n; int8_t nb[2*MAXN][3];
  int deg(int v)const{return v<n?1:3;}
  void rep(int v,int a,int b){for(int i=0;i<deg(v);i++)if(nb[v][i]==a){nb[v][i]=b;return;} abort();}
};
// split masks: side without leaf 0
inline u32 maskOf(const Tree&t,int v,int from,std::vector<u32>*out){
  if(v<t.n)return 1u<<v;
  u32 m=0;for(int i=0;i<3;i++){int w=t.nb[v][i];if(w!=from){u32 c=maskOf(t,w,v,out);if(out&&w>=t.n)out->push_back(c);m|=c;}}
  return m;
}
inline std::vector<u32> splits(const Tree&t){std::vector<u32>o;int r=t.nb[0][0];maskOf(t,r,0,&o);std::sort(o.begin(),o.end());return o;}
inline u64 hashRec(const Tree&t,int v,int from,u32&m){
  if(v<t.n){m=1u<<v;return 0;}
  u64 h=0;m=0;for(int i=0;i<3;i++){int w=t.nb[v][i];if(w!=from){u32 c;h+=hashRec(t,w,v,c);if(w>=t.n)h+=mix(c);m|=c;}}
  return h;
}
inline u64 thash(const Tree&t){u32 m;return hashRec(t,t.nb[0][0],0,m);}
// Newick (rooted at leaf 0)
inline std::string nwk(const Tree&t,int v,int from){
  if(v<t.n)return std::to_string(v);
  std::string s;for(int i=0;i<3;i++){int w=t.nb[v][i];if(w!=from){s+=s.empty()?"(":",";s+=nwk(t,w,v);}}
  return s+")";
}
inline std::string nwk(const Tree&t){return "(0,"+nwk(t,t.nb[0][0],0)+")";}
inline Tree parse(const std::string&s,int n){ // binary, "(0,(...))"
  Tree t;t.n=n;memset(t.nb,-1,sizeof t.nb);int nx=n;size_t p=0;
  std::function<int()> rec=[&]()->int{
    if(s[p]=='('){p++;int a=rec();if(s[p]!=',')abort();p++;int b=rec();if(s[p]!=')')abort();p++;
      int v=nx++;t.nb[v][0]=a;t.nb[v][1]=b;t.nb[a][a<n?0:2]=v;t.nb[b][b<n?0:2]=v;return v;}
    int x=0;while(p<s.size()&&isdigit(s[p]))x=10*x+s[p++]-'0';return x;};
  // strip the root: "(L,R)" joins L and R
  p=1;int a=rec();if(s[p]!=',')abort();p++;int b=rec();
  t.nb[a][a<n?0:2]=b;t.nb[b][b<n?0:2]=a;
  if(nx!=2*n-2)abort();
  return t;
}
template<class R> Tree randomTree(int n,R&rng){
  Tree t;t.n=n;memset(t.nb,-1,sizeof t.nb);
  std::vector<int>o(n);for(int i=0;i<n;i++)o[i]=i;std::shuffle(o.begin(),o.end(),rng);
  int c=n;for(int i=0;i<3;i++){t.nb[o[i]][0]=c;t.nb[c][i]=o[i];}
  std::vector<std::pair<int,int>>e={{o[0],c},{o[1],c},{o[2],c}};
  for(int i=3;i<n;i++){int j=rng()%e.size();auto[a,b]=e[j];int v=++c;t.rep(a,b,v);t.rep(b,a,v);t.nb[v][0]=a;t.nb[v][1]=b;t.nb[v][2]=o[i];t.nb[o[i]][0]=v;e[j]={a,v};e.push_back({b,v});e.push_back({o[i],v});}
  return t;
}
struct Move{int8_t p,q,u,w;}; // prune the side of p of edge p-q, regraft on edge u-w
inline Tree applyMove(Tree t,const Move&m){
  int x=-1,y=-1;for(int i=0;i<3;i++){int c=t.nb[m.q][i];if(c!=m.p){if(x<0)x=c;else y=c;}}
  t.rep(x,m.q,y);t.rep(y,m.q,x);
  t.rep(m.u,m.w,m.q);t.rep(m.w,m.u,m.q);
  t.nb[m.q][0]=m.p;t.nb[m.q][1]=m.u;t.nb[m.q][2]=m.w;return t;
}
inline void movesRec(const Tree&t,int v,int from,int p,int q,std::vector<Move>&o){
  if(v<t.n)return;
  for(int i=0;i<3;i++){int w=t.nb[v][i];if(w!=from){o.push_back({(int8_t)p,(int8_t)q,(int8_t)v,(int8_t)w});movesRec(t,w,v,p,q,o);}}
}
inline std::vector<Move> moves(const Tree&t){ // order must match Eng::scan
  std::vector<Move>o;
  for(int q=t.n;q<2*t.n-2;q++)for(int i=0;i<3;i++){int p=t.nb[q][i],x=t.nb[q][(i+1)%3],y=t.nb[q][(i+2)%3];
    movesRec(t,x,q,p,q,o);movesRec(t,y,q,p,q,o);}
  return o;
}
struct St{Z a,b;};
const int BL=32;
struct Eng{
  int n,k; i64 cnt; int W; std::vector<Z> leaf[MAXN]; // characters of A_k(T) with colour(leaf 0)=0
  static void enumT(const Tree&T,const std::function<void(u64,const Z*)>&f,u32 frac=1){ // f(block index, 5 bit planes of l(x,T))
    int n=T.n;u64 blocks=(n-1)>9?1ull<<(n-1-9):1;static const u64 pat[6]={0xaaaaaaaaaaaaaaaaull,0xccccccccccccccccull,0xf0f0f0f0f0f0f0f0ull,0xff00ff00ff00ff00ull,0xffff0000ffff0000ull,0xffffffff00000000ull};
    Z L[MAXN];L[0]=_mm512_setzero_si512();
    for(int i=0;i<6;i++)L[1+i]=_mm512_set1_epi64(pat[i]);
    L[7]=_mm512_set_epi64(-1,0,-1,0,-1,0,-1,0);L[8]=_mm512_set_epi64(-1,-1,0,0,-1,-1,0,0);L[9]=_mm512_set_epi64(-1,-1,-1,-1,0,0,0,0);
    std::vector<std::array<int,3>>ord;order(T,ord);
    for(u64 b=0;b<blocks;b++){if(frac>1&&mix(b+77)%frac)continue;for(int i=10;i<n;i++)L[i]=_mm512_set1_epi64((b>>(i-10)&1)?-1:0);
      Z P[5];planes(T,ord,L,P);f(b,P);}
  }
  static void order(const Tree&T,std::vector<std::array<int,3>>&o){
    std::function<void(int,int)>r=[&](int v,int f){if(v<T.n)return;int c[2],j=0;for(int i=0;i<3;i++)if(T.nb[v][i]!=f)c[j++]=T.nb[v][i];r(c[0],v);r(c[1],v);o.push_back({v,c[0],c[1]});};
    r(T.nb[0][0],0);
  }
  static inline void add(Z*P,Z c){for(int i=0;i<5;i++){Z t=_mm512_and_si512(P[i],c);P[i]=_mm512_xor_si512(P[i],c);c=t;}}
  static inline void planes(const Tree&T,const std::vector<std::array<int,3>>&o,const Z*L,Z*P){
    St s[2*MAXN];const Z one=_mm512_set1_epi64(-1);int n=T.n;
    for(int i=0;i<n;i++){s[i].b=L[i];s[i].a=_mm512_xor_si512(L[i],one);}
    for(int i=0;i<5;i++)P[i]=_mm512_setzero_si512();
    for(auto&t:o){Z u=comb(s[t[1]],s[t[2]],s[t[0]]);add(P,u);}
    int r=T.nb[0][0];Z u=_mm512_andnot_si512(_mm512_or_si512(_mm512_and_si512(s[0].a,s[r].a),_mm512_and_si512(s[0].b,s[r].b)),one);add(P,u);
  }
  static inline Z comb(const St&x,const St&y,St&r){Z a=_mm512_and_si512(x.a,y.a),b=_mm512_and_si512(x.b,y.b);const Z one=_mm512_set1_epi64(-1);Z u=_mm512_andnot_si512(_mm512_or_si512(a,b),one);r.a=_mm512_or_si512(a,u);r.b=_mm512_or_si512(b,u);return u;}
  static inline Z eq(const Z*P,int k){Z m=_mm512_set1_epi64(-1);for(int i=0;i<5;i++)m=(k>>i&1)?_mm512_and_si512(m,P[i]):_mm512_andnot_si512(P[i],m);return m;}
  Eng(const Tree&T,int k_,u32 frac=1):n(T.n),k(k_){ // frac>1: only every frac-th block of 512 colourings, for search guidance

    std::vector<u32>xs;
    enumT(T,[&](u64 b,const Z*P){alignas(64)u64 m[8];_mm512_store_si512(m,eq(P,k));for(int j=0;j<8;j++)for(u64 w=m[j];w;w&=w-1)xs.push_back((u32)((b<<9|j<<6|__builtin_ctzll(w))<<1));},frac);
    cnt=xs.size();W=(cnt+511)/512;
    for(int i=0;i<n;i++){leaf[i].assign(W,_mm512_setzero_si512());u64*d=(u64*)leaf[i].data();for(i64 j=0;j<cnt;j++)if(xs[j]>>i&1)d[j>>6]|=1ull<<(j&63);}
  }
  i64 Nk()const{return 2*cnt;}
  // sum of l(x,S)-k and of (k-l(x,S))_+ (full sums, already doubled)
  void eval(const Tree&S,i64&E,i64&neg)const{
    std::vector<std::array<int,3>>o;order(S,o);E=0;neg=0;Z L[MAXN];i64 pc[5]={0};
    std::vector<i64>ng(k,0);
    for(int w=0;w<W;w++){for(int i=0;i<n;i++)L[i]=leaf[i][w];Z P[5];planes(S,o,L,P);
      for(int i=0;i<5;i++)pc[i]+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(P[i]));
      for(int j=1;j<k;j++)ng[j]+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(eq(P,j)));}
    for(int i=0;i<5;i++)E+=pc[i]<<i;
    for(int j=1;j<k;j++)neg+=ng[j]*(k-j); // padding has l=0
    E=2*(E-cnt*k);neg*=2;
  }
  // E and sum of (l(x,S)-k)^2, full sums
  void eval2(const Tree&S,i64&E,i64&sq)const{
    std::vector<std::array<int,3>>o;order(S,o);Z L[MAXN];int mx=n/2;i64 h[MAXN]={0},s=0;
    for(int w=0;w<W;w++){for(int i=0;i<n;i++)L[i]=leaf[i][w];Z P[5];planes(S,o,L,P);
      for(int j=1;j<=mx;j++)if(j!=k)h[j]+=_mm512_reduce_add_epi64(_mm512_popcnt_epi64(eq(P,j)));}
    E=sq=0;for(int j=1;j<=mx;j++){E+=h[j]*(j-k);sq+=h[j]*(j-k)*(j-k);s+=h[j];}E*=2;sq*=2; // every character has 1<=l<=n/2
  }
  // lengths of all SPR neighbours: out[i] = E(applyMove(S, moves(S)[i])) (full sums)
  struct Scan{const Eng&e;const Tree&S;std::vector<i64>&out;size_t pos;const Z*lf[MAXN];int len;St*msg;St pr[BL];St stk[2*MAXN][BL];
    std::vector<i64>here;
    St*M(int v,int slot){return msg+(v*3+slot)*BL;}
    int slot(int v,int w){for(int i=0;i<S.deg(v);i++)if(S.nb[v][i]==w)return i;abort();}
    void rec(int v,int from,const St*in,int d){ // in = message from the "from" side into v
      if(v<S.n)return;
      for(int i=0;i<3;i++){int w=S.nb[v][i];if(w==from)continue;int o=3-i-slot(v,from);int w2=S.nb[v][o];
        const St*m2=M(w2,slot(w2,v)),*mw=M(w,slot(w,v));St*r=stk[d];__m512i c=_mm512_setzero_si512();const Z one=_mm512_set1_epi64(-1);
        for(int j=0;j<len;j++){comb(in[j],m2[j],r[j]);St ed;comb(r[j],mw[j],ed);
          Z u=_mm512_andnot_si512(_mm512_or_si512(_mm512_and_si512(ed.a,pr[j].a),_mm512_and_si512(ed.b,pr[j].b)),one);
          c=_mm512_add_epi64(c,_mm512_popcnt_epi64(u));}
        out[pos++]+=_mm512_reduce_add_epi64(c);
        rec(w,v,r,d+1);}
    }
  };
  void scan(const Tree&S,std::vector<i64>&out,size_t nm)const{
    out.assign(nm,0);std::vector<St>msg((2*n)*3*BL);
    static thread_local std::vector<i64>base;base.assign(3*n,0);
    Scan*s=new(std::align_val_t(64)) Scan{*this,S,out};s->msg=msg.data();
    const Z one=_mm512_set1_epi64(-1);
    // directed edge order: up pass (towards leaf 0) then down pass
    std::vector<std::array<int,3>>o;order(S,o);std::vector<int>par(2*n,-1);par[S.nb[0][0]]=0;for(auto it=o.rbegin();it!=o.rend();++it){par[(*it)[1]]=(*it)[0];par[(*it)[2]]=(*it)[0];}
    i64 total=0;std::vector<std::array<i64,3>>orig(2*n,{0,0,0});
    for(int w0=0;w0<W;w0+=BL){int len=std::min(BL,W-w0);s->len=len;
      for(int i=0;i<n;i++){St*m=s->M(i,0);const Z*l=leaf[i].data()+w0;for(int j=0;j<len;j++){m[j].b=l[j];m[j].a=_mm512_xor_si512(l[j],one);}}
      __m512i c=_mm512_setzero_si512();
      for(auto&t:o){int v=t[0];St*r=s->M(v,s->slot(v,par[v])),*x=s->M(t[1],s->slot(t[1],v)),*y=s->M(t[2],s->slot(t[2],v));for(int j=0;j<len;j++)c=_mm512_add_epi64(c,_mm512_popcnt_epi64(comb(x[j],y[j],r[j])));}
      {int r0=S.nb[0][0];St*x=s->M(0,0),*y=s->M(r0,s->slot(r0,0)),z;for(int j=0;j<len;j++)c=_mm512_add_epi64(c,_mm512_popcnt_epi64(comb(x[j],y[j],z)));}
      total+=_mm512_reduce_add_epi64(c);
      for(auto it=o.rbegin();it!=o.rend();++it){int v=(*it)[0];St*up=s->M(par[v],s->slot(par[v],v));
        for(int h=1;h<3;h++){int ch=(*it)[h],ot=(*it)[3-h];St*r=s->M(v,s->slot(v,ch)),*y=s->M(ot,s->slot(ot,v));for(int j=0;j<len;j++)comb(up[j],y[j],r[j]);}}
      s->pos=0;
      for(int q=n;q<2*n-2;q++)for(int i=0;i<3;i++){int p=S.nb[q][i],x=S.nb[q][(i+1)%3],y=S.nb[q][(i+2)%3];
        St*mp=s->M(p,s->slot(p,q)),*mx=s->M(x,s->slot(x,q)),*my=s->M(y,s->slot(y,q));
        c=_mm512_setzero_si512();
        for(int j=0;j<len;j++){s->pr[j]=mp[j];St ed;comb(mx[j],my[j],ed);St z;c=_mm512_add_epi64(c,_mm512_popcnt_epi64(comb(ed,mp[j],z)));}
        orig[q][i]+=_mm512_reduce_add_epi64(c);
        s->rec(x,q,my,0);s->rec(y,q,mx,0);}
      if(s->pos!=nm)abort();
    }
    // out currently holds the regraft cost; turn into E
    size_t pos=0;
    for(int q=n;q<2*n-2;q++)for(int i=0;i<3;i++){size_t c0=pos;std::vector<Move>tmp;int p=S.nb[q][i],x=S.nb[q][(i+1)%3],y=S.nb[q][(i+2)%3];movesRec(S,x,q,p,q,tmp);movesRec(S,y,q,p,q,tmp);
      for(size_t j=0;j<tmp.size();j++)out[c0+j]=2*(total-orig[q][i]+out[c0+j]-cnt*k);pos+=tmp.size();}
    s->~Scan();operator delete(s,std::align_val_t(64));
  }
};
// Unlabelled shapes: canonical string from the centroid-free approach (minimum over leaf rootings is slow, so root at centre edge/node by leaf count)
inline std::string canonR(const Tree&t,int v,int from){if(v<t.n)return "x";std::vector<std::string>c;for(int i=0;i<3;i++)if(t.nb[v][i]!=from)c.push_back(canonR(t,t.nb[v][i],v));std::sort(c.begin(),c.end());std::string s="(";for(auto&x:c)s+=x;return s+")";}
inline int sizeR(const Tree&t,int v,int from){if(v<t.n)return 1;int s=0;for(int i=0;i<3;i++)if(t.nb[v][i]!=from)s+=sizeR(t,t.nb[v][i],v);return s;}
inline std::string canon(const Tree&t){
  int v=t.nb[0][0],from=-1;
  while(true){int go=-1;for(int i=0;i<3;i++){int w=t.nb[v][i];if(w==from)continue;int s=sizeR(t,w,v);if(2*s==t.n){auto a=canonR(t,w,v),b=canonR(t,v,w);return a<b?a+"|"+b:b+"|"+a;}if(2*s>t.n)go=w;}
    if(go<0)return canonR(t,v,-1);from=v;v=go;}
}
inline std::vector<Tree> shapes(int N){
  std::mt19937 r(1);std::vector<Tree>cur={randomTree(4,r)};
  for(int n=5;n<=N;n++){std::vector<Tree>nx;std::unordered_set<std::string>seen;
    for(auto&t0:cur){Tree t;t.n=n;memset(t.nb,-1,sizeof t.nb);auto f=[&](int v){return v<n-1?v:v+1;};
      for(int v=0;v<2*(n-1)-2;v++)for(int i=0;i<t0.deg(v);i++)t.nb[f(v)][i]=f(t0.nb[v][i]);
      int c=2*n-3,l=n-1;
      for(int v=n;v<c;v++)for(int i=0;i<3;i++){int w=t.nb[v][i];if(w>v)continue;Tree u=t;u.rep(v,w,c);u.rep(w,v,c);u.nb[c][0]=v;u.nb[c][1]=w;u.nb[c][2]=l;u.nb[l][0]=c;if(seen.insert(canon(u)).second)nx.push_back(u);}}
    cur=nx;}
  return cur;
}
