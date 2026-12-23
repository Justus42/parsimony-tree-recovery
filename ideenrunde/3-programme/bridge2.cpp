// Bridge for arbitrary pairs of trees at n=3k+3: minimise q = D_{k,2}/D_{k,k+1} by local search over (T,S).
// D_{k,2}: all 2^(n-1) two-colourings with l(x,T)=k. D_{k,k+1}: characters without homoplasy on T with k+1 classes.
// Usage: bridge2 k seconds seed mode   mode 0: free search, 1: S differs from T in every step by >= 3 cherries' worth of moves
//        (start from independent random trees, only far pairs kept: Robinson-Foulds distance > (n-3)/2)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned u32;
int n;
struct Tr{ vector<array<int,2>> a; }; // edges as adjacency: use parent form rooted at leaf n-1: ch of inner nodes n..2n-3 (postorder)
struct U{ vector<vector<int>> g; }; // unrooted: 2n-2 nodes
static U rnd(mt19937&r){ U t; t.g.resize(2*n-2); auto con=[&](int a,int b){t.g[a].push_back(b);t.g[b].push_back(a);}; int nx=n; con(0,nx);con(1,nx);con(2,nx);nx++; vector<int> p(n); iota(p.begin(),p.end(),0);
  for(int i=3;i<n;i++){ vector<pair<int,int>> e; for(int v=0;v<nx;v++) if(v<i||v>=n) for(int w:t.g[v]) if(v<w) e.push_back({v,w}); auto [x,y]=e[r()%e.size()]; auto del=[&](int a,int b){t.g[a].erase(find(t.g[a].begin(),t.g[a].end(),b));}; del(x,y);del(y,x); con(x,nx);con(y,nx);con(i,nx);nx++; }
  shuffle(p.begin(),p.end(),r); U s; s.g.resize(2*n-2); for(int v=0;v<2*n-2;v++) for(int w:t.g[v]) s.g[v<n?p[v]:v].push_back(w<n?p[w]:w); return s; }
static U spr(const U&t,mt19937&r){ // move a random leaf or subtree
  for(;;){ U s=t; int v=n+r()%(n-2); int j=r()%3; int a=s.g[v][j],b=s.g[v][(j+1)%3],c=s.g[v][(j+2)%3]; // keep v with a, remove from b-c
    auto rep=[&](int x,int o,int w){*find(s.g[x].begin(),s.g[x].end(),o)=w;}; rep(b,v,c);rep(c,v,b); s.g[v]={a};
    vector<char> in(2*n-2,0); function<void(int,int)> f=[&](int x,int p){in[x]=1; for(int w:s.g[x]) if(w!=p) f(w,x);}; f(v,-1); vector<pair<int,int>> e; for(int x=0;x<2*n-2;x++) if(!in[x]) for(int w:s.g[x]) if(x<w) e.push_back({x,w});
    if(e.size()<2) continue; auto [x,y]=e[r()%e.size()]; if((x==b&&y==c)||(x==c&&y==b)) continue; rep(x,y,v);rep(y,x,v); s.g[v]={a,x,y}; return s; } }
struct Post{ vector<array<int,3>> o; }; // (node,child,child), rooted at leaf n-1
static Post post(const U&t){ Post p; function<void(int,int)> f=[&](int v,int q){ if(v<n) return; int c[2],m=0; for(int w:t.g[v]) if(w!=q) c[m++]=w; f(c[0],v);f(c[1],v); p.o.push_back({v,c[0],c[1]});}; f(t.g[n-1][0],n-1); return p; }
static vector<u32> splits(const U&t){ vector<u32> s; Post p=post(t); vector<u32> m(2*n-2); for(int i=0;i<n;i++) m[i]=1u<<i; for(auto&o:p.o){ m[o[0]]=m[o[1]]|m[o[2]]; if(o[0]!=t.g[n-1][0]) s.push_back(m[o[0]]);} sort(s.begin(),s.end()); return s; }
static void lens(const Post&p,int top,vector<unsigned char>&l){ // all 2^(n-1) colourings, bit parallel over 64 at a time, leaf n-1 fixed to 0
  size_t W=1ull<<(n-1-6); vector<unsigned long long> A(2*n-2),B(2*n-2); static const unsigned long long lo[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
  l.resize(W*5*8); auto*out=(unsigned long long*)l.data();
  for(size_t w=0;w<W;w++){ for(int i=0;i<n-1;i++){ unsigned long long x= i<6?lo[i]:((w>>(i-6)&1)?~0ull:0ull); A[i]=~x;B[i]=x; } unsigned long long c[5]={0,0,0,0,0}; auto addb=[&](unsigned long long e){ for(int q=0;q<5;q++){ unsigned long long t=c[q]&e; c[q]^=e; e=t; } };
    for(auto&o:p.o){ unsigned long long a=A[o[1]]&A[o[2]],b=B[o[1]]&B[o[2]],e=~(a|b); a|=e;b|=e; A[o[0]]=a;B[o[0]]=b; addb(e);} addb(~A[top]); for(int q=0;q<5;q++) out[w*5+q]=c[q]; } }
static bool eval(const U&T,const U&S,int k,long&d2,long&dc){ Post pt=post(T),ps=post(S); static thread_local vector<unsigned char> a,b; lens(pt,T.g[n-1][0],a); lens(ps,S.g[n-1][0],b); size_t W=1ull<<(n-7); auto*x=(unsigned long long*)a.data(),*y=(unsigned long long*)b.data(); d2=0; for(size_t w=0;w<W;w++){ unsigned long long m=~0ull; for(int q=0;q<5;q++) m&= (k>>q&1)?x[w*5+q]:~x[w*5+q]; if(!m) continue; long s=0; for(int q=0;q<5;q++) s+=(long)__builtin_popcountll(m&y[w*5+q])<<q; d2+=s-(long)k*__builtin_popcountll(m); }
  // convex characters: choose k edges of T; components must all contain leaves; dedupe by the leaf partition
  vector<int> par(2*n-2,-1); for(auto&o:pt.o){par[o[1]]=o[0];par[o[2]]=o[0];} int top=T.g[n-1][0]; // edges: v above for all v except n-1 (edge top - leaf n-1 is "top")
  vector<int> ord; for(int i=pt.o.size()-1;i>=0;i--) ord.push_back(pt.o[i][0]); vector<int> ev; for(int v=0;v<2*n-2;v++) if(v!=n-1) ev.push_back(v);
  int E=ev.size(); vector<int> c(k); iota(c.begin(),c.end(),0); unordered_set<unsigned long long> seen; dc=0; vector<int> comp(2*n-2); vector<char> cut(2*n-2,0);
  while(true){ fill(cut.begin(),cut.end(),0); for(int i:c) cut[ev[i]]=1; int nc=1; comp[n-1]=0; comp[top]=cut[top]?nc++:0; for(int v:ord) if(v!=top) comp[v]=cut[v]?nc++:comp[par[v]]; u32 has=1; for(int v=0;v<n-1;v++){ comp[v]=(v==top)?comp[v]:cut[v]?nc++:comp[par[v]]; has|=1u<<comp[v]; }
    if((int)__builtin_popcount(has)==k+1){ int re[32]; memset(re,-1,sizeof re); int q=0; unsigned long long h=0; vector<u32> f(2*n-2); for(int v=0;v<n;v++){ int&r=re[comp[v]]; if(r<0) r=q++; h=h*7919u+r+1; h^=h>>29; h*=0x9E3779B97F4A7C15ull; f[v]=1u<<r; } if(seen.insert(h).second){ int l=0; for(auto&o:ps.o){ u32 z=f[o[1]]&f[o[2]]; if(!z){z=f[o[1]]|f[o[2]];l++;} f[o[0]]=z;} l+=!(f[S.g[n-1][0]]&f[n-1]); dc+=l-k; } }
    int i=k-1; while(i>=0&&c[i]==E-k+i) i--; if(i<0) break; c[i]++; for(int j=i+1;j<k;j++) c[j]=c[j-1]+1; } return dc>0; }
static string str(const U&t){ function<string(int,int)> f=[&](int v,int p){ if(v<n) return to_string(v); string s="("; for(int w:t.g[v]) if(w!=p) s+=(s.size()>1?",":"")+f(w,v); return s+")"; }; return to_string(n-1)+":"+f(t.g[n-1][0],n-1); }
int main(int c,char**v){ int k=atoi(v[1]); n=3*k+3; double sec=atof(v[2]); int mode=atoi(v[4]); double t0=omp_get_wtime(); double best=1e18; string bs; long ev=0; map<int,double> byrf;
  #pragma omp parallel
  { mt19937 r(atoi(v[3])*1000+omp_get_thread_num()); while(omp_get_wtime()-t0<sec){ U T=rnd(r),S=rnd(r); double q=1e18; int idle=0; long d2=0,dc=0; while(idle<60*k&&omp_get_wtime()-t0<sec){ U T2=T,S2=S; int w=r()%3; if(w!=1) S2=spr(S,r); if(w!=0) T2=spr(T,r); auto a=splits(T2),b=splits(S2); vector<u32> z; set_intersection(a.begin(),a.end(),b.begin(),b.end(),back_inserter(z)); int rf=n-3-(int)z.size(); if(rf==0||(mode&&2*rf<=n-3)){idle++;continue;}
        long x,y; if(!eval(T2,S2,k,x,y)) {idle++;continue;} double p=(double)x/y;
        #pragma omp critical
        { ev++; if(!byrf.count(rf)||p<byrf[rf]) byrf[rf]=p; if(p<best){best=p;bs=" D2="+to_string(x)+" Dconv="+to_string(y)+"\n  T="+str(T2)+"\n  S="+str(S2);} }
        if(p<=q){ if(p<q) idle=0; else idle++; q=p;T=T2;S=S2; } else idle++; } } }
  printf("k=%d n=%d mode %d pairs %ld min q=%.5f%s\n  min by number of splits of T missing in S:",k,n,mode,ev,best,bs.c_str()); for(auto&[a,b]:byrf) printf(" %d:%.4f",a,b); puts(""); }
