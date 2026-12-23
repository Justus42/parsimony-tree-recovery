// Trees rooted at leaf 0 (leaves 0..n-1, inner nodes n..2n-3) and Fitch lengths of all colourings with leaf 0 fixed,
// 512 colourings at a time (AVX-512 with VPOPCNTDQ needed).  lam() gives Sum t(s-t) and Sum t^2(s-t), Lam() the value Lambda/2.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
// tree rooted at leaf 0; leaves 1..n-1, internal n..2n-3 ; root = top node (child of leaf 0)
struct Tr{int n; int par[64],c[64][2],root;
 bool leaf(int v)const{return v<n;}
 string str(int v)const{ if(v<n) return to_string(v); return "("+str(c[v][0])+","+str(c[v][1])+")";}
 string str()const{return "(0,"+str(root)+")";}
};
// remove subtree v (v!=root) : frees parent node p, returns p
inline void rep(Tr&t,int p,int a,int b){ if(p<0){t.root=b;} else t.c[p][t.c[p][1]==a]=b; if(b>=0)t.par[b]=p;}
inline int cut(Tr&t,int v){int p=t.par[v],s=t.c[p][t.c[p][0]==v]; rep(t,t.par[p],p,s); t.par[v]=-2; return p;}
inline void ins(Tr&t,int v,int p,int e){ // subdivide edge above e by p with child v
 int g=t.par[e]; rep(t,g,e,p); t.c[p][0]=e;t.c[p][1]=v;t.par[e]=p;t.par[v]=p;}
inline bool under(const Tr&t,int x,int v){while(x>=0){if(x==v)return 1;x=t.par[x];}return 0;}
struct Ev{ // bit planes
 static const int MP=5;
 vector<__m512i> buf; int W; int n; vector<__m512i> leafb;
 void init(int n_){n=n_; int b=n-1; W= b>9? 1<<(b-9):1; leafb.resize(W*64); 
  for(int l=1;l<n;l++) for(int w=0;w<W;w++){ int k=l-1; if(k>=9) leafb[l*W+w]=_mm512_set1_epi64((w>>(k-9))&1?-1:0); else {u64 a[8]; for(int q=0;q<8;q++){u64 r=0; for(int i=0;i<64;i++){int idx=q*64+i; if(idx>>k&1) r|=1ull<<i;} a[q]=r;} leafb[l*W+w]=_mm512_loadu_si512(a);}}
 }
};
struct Planes{__m512i p[5];};
// evaluate counts for word w ; map leaf label-> leaf bits index
static inline void fitch(const Tr&t,const int*ord,int no,const Ev&e,int w,Planes&o,const int*mp){
 static thread_local __m512i P[64],M[64]; const __m512i one=_mm512_set1_epi64(-1);
 for(int l=1;l<t.n;l++) if(mp[l]>=0){P[l]=e.leafb[mp[l]*e.W+w];M[l]=_mm512_xor_si512(P[l],one);}
 for(int q=0;q<5;q++)o.p[q]=_mm512_setzero_si512();
 auto add=[&](__m512i c){for(int q=0;q<5;q++){__m512i nc=_mm512_and_si512(o.p[q],c);o.p[q]=_mm512_xor_si512(o.p[q],c);c=nc;}};
 for(int k=0;k<no;k++){int v=ord[k],a=t.c[v][0],b=t.c[v][1];
  __m512i ip=_mm512_and_si512(P[a],P[b]),im=_mm512_and_si512(M[a],M[b]);
  __m512i em=_mm512_ternarylogic_epi64(ip,im,im,0x03); // ~(ip|im)
  em=_mm512_xor_si512(_mm512_or_si512(ip,im),one);
  P[v]=_mm512_or_si512(ip,em);M[v]=_mm512_or_si512(im,em); add(em);}
 // leaf 0 has color + : cost if P[root]==0
 add(_mm512_xor_si512(P[t.root],one));
}
static int post(const Tr&t,int*ord){int no=0; static thread_local int st[128];int sp=0; if(t.root<t.n)return 0; st[sp++]=t.root; while(sp){int v=st[--sp];ord[no++]=v; for(int k=0;k<2;k++)if(t.c[v][k]>=t.n)st[sp++]=t.c[v][k];} reverse(ord,ord+no);return no;}
static inline ll pc(__m512i a){return _mm512_reduce_add_epi64(_mm512_popcnt_epi64(a));}
// returns Lambda(T,S)*? over 2^(n-1) colourings (half); n leaves actual count nn
struct Res{ll tW,t2W,W2;};
static Res lam(const Tr&T,const Tr&S,const Ev&e,const int*mp){
 int o1[64],o2[64];int a=post(T,o1),b=post(S,o2); Res r{0,0,0};
 ll ts[5][5]={},tts[5][5][5]={},tt[5][5]={},ttt[5][5][5]={};
 ll A1=0,A2=0;
 for(int w=0;w<e.W;w++){Planes t,s;fitch(T,o1,a,e,w,t,mp);fitch(S,o2,b,e,w,s,mp);
  for(int i=0;i<4;i++)for(int j=i;j<4;j++){__m512i q=_mm512_and_si512(t.p[i],t.p[j]); ll m=(i==j?1:2)<<(i+j); 
    for(int k=0;k<4;k++){ll d=(ll)pc(_mm512_and_si512(q,s.p[k]))-pc(_mm512_and_si512(q,t.p[k])); A2+=m*d<<k; if(i==j)A1+=(d<<i)<<k;}}}
 int bits=e.W==1? e.n-1:0; if(bits&&bits<9){A1>>=(9-bits);A2>>=(9-bits);}
 r.tW=A1;r.t2W=A2;return r;}
static inline ll Lam(const Res&r,int n){return -3*r.t2W+(2*n-7)*r.tW;}
