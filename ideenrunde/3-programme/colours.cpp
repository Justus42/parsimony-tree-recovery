// Exhaustive test of the r-colour version of Fischer's conjecture, split by the number m of colour classes.
// D_{k,m}(T,S) = sum over partitions x of the leaves into exactly m classes with l(x,T)=k of (l(x,S)-k).
// Prints, for every (k,m), the minimum over all S != T and all shapes of T, and the number of S with value <= 0.
// Usage: colours n [maxclasses]    g++ -O3 -march=native -fopenmp
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8;
int n, MC;
struct Tree { vector<array<int,2>> kids; int top; };  // node ids: leaves 0..n-2, inner n.. ; leaf n-1 joined to top
static void build(const vector<int>&ins, Tree&t, vector<int>&par){
  // tree on leaves 0..n-2 rooted at the neighbour of leaf n-1; leaf i (>=1) is inserted on the edge above node ins[i]
  par.assign(2*n,-1); int nx=n; int root=0;
  vector<array<int,2>> ch(2*n,{-1,-1});
  for(int i=1;i<n-1;i++){ int v=ins[i]; int p=par[v]; int w=nx++; ch[w]={v,i}; par[v]=w; par[i]=w; par[w]=p;
    if(p<0) root=w; else { if(ch[p][0]==v) ch[p][0]=w; else ch[p][1]=w; } }
  t.kids.clear(); t.top=root;
  // postorder, relabel inner nodes in order
  vector<int> id(2*n); for(int i=0;i<n;i++) id[i]=i; int c=n;
  function<void(int)> rec=[&](int v){ if(v<n) return; rec(ch[v][0]); rec(ch[v][1]); t.kids.push_back({id[ch[v][0]],id[ch[v][1]]}); id[v]=c++; };
  rec(root); t.top=id[root];
}
static string canon(const Tree&t){ // unrooted shape: smallest rooted code over all leaf rootings
  int N=n+(int)t.kids.size(); vector<vector<int>> adj(N);
  auto add=[&](int a,int b){adj[a].push_back(b);adj[b].push_back(a);};
  for(size_t i=0;i<t.kids.size();i++){ add(n+i,t.kids[i][0]); add(n+i,t.kids[i][1]); } add(n-1,t.top);
  function<string(int,int)> f=[&](int v,int p){ if(adj[v].size()==1&&p>=0) return string("o"); vector<string> s; for(int w:adj[v]) if(w!=p) s.push_back(f(w,v)); sort(s.begin(),s.end()); string r="("; for(auto&q:s) r+=q; return r+")"; };
  string best; for(int i=0;i<n;i++){ string s=f(i,-1); if(best.empty()||s<best) best=s; } return best;
}
static void fitch(const Tree&t,const vector<vector<u8>>&leaf,size_t N,vector<vector<u8>>&buf,vector<u8>&len){
  fill(len.begin(),len.end(),0);
  auto get=[&](int v)->const u8*{ return v<n?leaf[v].data():buf[v-n].data(); };
  auto step=[&](const u8*__restrict a,const u8*__restrict b,u8*__restrict o,u8*__restrict l){
    for(size_t i=0;i<N;i++){ u8 c=a[i]&b[i]; u8 e=(c==0); o[i]=c|((u8)(-e)&(a[i]|b[i])); l[i]+=e; } };
  for(size_t j=0;j<t.kids.size();j++) step(get(t.kids[j][0]),get(t.kids[j][1]),buf[j].data(),len.data());
  step(get(t.top),leaf[n-1].data(),buf[n-2].data(),len.data());
}
int main(int c,char**v){ n=atoi(v[1]); MC=c>2?atoi(v[2]):min(n,8);
  vector<vector<u8>> col; vector<int> cls; // partitions
  { vector<u8> x(n,0); function<void(int,int)> g=[&](int i,int m){ if(i==n){ if(m>=2){ col.push_back(x); cls.push_back(m);} return; } for(int q=0;q<min(m+1,MC);q++){ x[i]=q; g(i+1,max(m,q+1)); } }; g(0,0); }
  size_t N=col.size(); fprintf(stderr,"%zu partitions\n",N);
  vector<vector<int>> all; { vector<int> ins(n,0); function<void(int,int)> g=[&](int i,int nx){ if(i==n-1){ all.push_back(ins); return;} for(int e=0;e<nx;e++){ if(e>=i&&e<n) continue; ins[i]=e; g(i+1,nx+1);} }; g(1,n); }
  // nodes available before inserting leaf i: leaves 0..i-1 and inner nodes n..n+i-2
  fprintf(stderr,"%zu trees\n",all.size());
  map<string,Tree> shapes; vector<int> par;
  for(auto&s:all){ Tree t; build(s,t,par); string k=canon(t); if(!shapes.count(k)) shapes[k]=t; if(shapes.size()>=(size_t)(n==10?11:n==9?6:n==8?4:n==7?2:n==6?2:n==11?18:1)) break; }
  map<int,pair<double,long>> br; // bridge: min over pairs of D_{k,2}/D_{k,k+1}, n>=3k+3
  map<pair<int,int>,array<long,3>> res; // min, number <=0, number <0
  for(auto&[nm,T]:shapes){
    vector<vector<u8>> leaf(n,vector<u8>(N)),buf(n,vector<u8>(N)); vector<u8> len(N);
    for(int i=0;i<n;i++) for(size_t j=0;j<N;j++) leaf[i][j]=1<<col[j][i];
    fitch(T,leaf,N,buf,len);
    vector<int> ord(N); iota(ord.begin(),ord.end(),0);
    auto key=[&](int j){return cls[j]*64+len[j];}; stable_sort(ord.begin(),ord.end(),[&](int a,int b){return key(a)<key(b);});
    vector<array<long,3>> grp; for(size_t j=0;j<N;j++){ int q=key(ord[j]); if(grp.empty()||grp.back()[0]!=q) grp.push_back({q,(long)j,(long)j}); grp.back()[2]=j+1; }
    vector<vector<u8>> L2(n,vector<u8>(N)); for(int i=0;i<n;i++) for(size_t j=0;j<N;j++) L2[i][j]=leaf[i][ord[j]];
    int G=grp.size(); vector<long> mn(G,LONG_MAX),ze(G,0),ne(G,0);
    #pragma omp parallel
    { vector<vector<u8>> b(n,vector<u8>(N)); vector<u8> l(N); vector<long> m1(G,LONG_MAX),z1(G,0),n1(G,0); map<int,pair<double,long>> b1; vector<int> p; Tree S;
      #pragma omp for schedule(dynamic,64)
      for(size_t i=0;i<all.size();i++){ build(all[i],S,p); fitch(S,L2,N,b,l);
        vector<long> d(G); bool same=true;
        for(int g=0;g<G;g++){ long s=0; const u8*q=l.data(); for(long j=grp[g][1];j<grp[g][2];j++) s+=q[j]; long k=grp[g][0]%64; d[g]=s-k*(grp[g][2]-grp[g][1]); if(k==1&&d[g]!=0) same=false; }
        if(same) continue; // k=1 characters determine the tree
        for(int g=0;g<G;g++) if(grp[g][0]/64==2){ int k=grp[g][0]%64; if(n<3*k+3) continue; for(int h=0;h<G;h++) if(grp[h][0]==(k+1)*64+k){ double q=(double)d[g]/d[h]; auto it=b1.find(k); if(it==b1.end()||q<it->second.first) b1[k]={q,1}; else if(q==it->second.first) it->second.second++; } }
        for(int g=0;g<G;g++){ m1[g]=min(m1[g],d[g]); z1[g]+=d[g]<=0; n1[g]+=d[g]<0; } }
      #pragma omp critical
      { for(auto&[k,x]:b1){ auto it=br.find(k); if(it==br.end()||x.first<it->second.first) br[k]=x; else if(x.first==it->second.first) it->second.second+=x.second; }
      for(int g=0;g<G;g++){ mn[g]=min(mn[g],m1[g]); ze[g]+=z1[g]; ne[g]+=n1[g]; } } }
    for(int g=0;g<G;g++){ auto kk=make_pair((int)(grp[g][0]/64),(int)(grp[g][0]%64)); if(!res.count(kk)) res[kk]={LONG_MAX,0,0}; auto&r=res[kk]; r[0]=min(r[0],mn[g]); r[1]+=ze[g]; r[2]+=ne[g]; }
    // sizes of the groups depend on T for m>=3 ?
    printf("shape %s :",nm.c_str()); for(auto&g:grp) if(g[0]/64<=3) printf(" N(m%ld,k%ld)=%ld",g[0]/64,g[0]%64,g[2]-g[1]); puts("");
  }
  for(auto&[k,x]:br) printf("bridge k=%d: min D_{k,2}/D_{k,k+1} = %.6f, attained by %ld pairs\n",k,x.first,x.second);
  printf("n=%d\n m k   min D   #(D<=0)  #(D<0)\n",n); for(auto&[k,r]:res) printf("%2d %2d %8ld %8ld %8ld\n",k.first,k.second,r[0],r[1],r[2]);
}
