#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL; typedef vector<ll> V;
typedef array<int,2> N2;
struct Tr{int n; vector<N2> ch; int root;}; // nodes 0..n-1 leaves; internal n..; root = subtree hanging opposite leaf 0
// build by inserting leaves 1..n-1 : tree on leaf 0 -- root
struct B{ // editable
  int n; vector<int> par; vector<N2> ch; int root,cnt;};
inline Tr mk(int n,const vector<int>&code){ // code[i] for i=2..n-1 in [0,2i-3) edge index : existing nodes order
  Tr t;t.n=n;t.ch.assign(2*n,{-1,-1});vector<int>par(2*n,-1);vector<int>nodes={1};int root=1,nx=n;
  for(int i=2;i<n;i++){int v=nodes[code[i]];int p=par[v];int w=nx++;t.ch[w]={v,i};par[v]=w;par[i]=w;par[w]=p;
    if(p<0)root=w;else for(int&c:t.ch[p])if(c==v)c=w; nodes.push_back(i);nodes.push_back(w);}
  t.root=root;return t;}
inline Tr rnd(int n,mt19937&g){vector<int>c(n);for(int i=2;i<n;i++)c[i]=g()%(2*i-3+0>0?2*i-3:1);return mk(n,c);}
inline string str(const Tr&t,int v){if(v<t.n)return to_string(v);string a=str(t,t.ch[v][0]),b=str(t,t.ch[v][1]);return "("+a+","+b+")";}
inline string str(const Tr&t){return "(0,"+str(t,t.root)+")";}
inline void rec(const Tr&t,int v,const uint8_t*, vector<uint8_t>&A, vector<uint8_t>&len, vector<uint8_t>&out){}
// lengths for all x in 2^(n-1), leaf0 colour 0, bit i-1 = colour of leaf i
inline void lens(const Tr&t,vector<uint8_t>&L){int M=1<<(t.n-1);L.assign(M,0);
  vector<int>ord;function<void(int)>f=[&](int v){if(v<t.n)return;f(t.ch[v][0]);f(t.ch[v][1]);ord.push_back(v);};f(t.root);
  static thread_local vector<vector<uint8_t>> S;S.resize(2*t.n);
  for(int i=1;i<t.n;i++){S[i].resize(M);uint8_t*p=S[i].data();for(int x=0;x<M;x++)p[x]=1+((x>>(i-1))&1);}
  for(int v:ord){S[v].resize(M);uint8_t*a=S[t.ch[v][0]].data(),*b=S[t.ch[v][1]].data(),*c=S[v].data(),*l=L.data();
    for(int x=0;x<M;x++){uint8_t i=a[x]&b[x];uint8_t z=(i==0);c[x]=i|(z*3);l[x]+=z;}}
  uint8_t*c=S[t.root].data();for(int x=0;x<M;x++)L[x]+=(c[x]==2);}
// joint -> R coefficients (Delta=2z(1-z)R)
inline V Rof(const V&D){ // D: Delta coefs over all 2^n
  V r;ll s=0;for(size_t k=0;k<D.size();k++){s+=D[k];if(k>=1)r.push_back(s/2);}
  while(r.size()&&!r.back())r.pop_back();return r;}
// [w^k]u^e
inline double uc(int k,int e){if(k==0)return 1;if(e==0)return 0;double r=e;for(int i=1;i<k;i++)r*=(3.0*k+e-2*i)/(i);return r/k;}
inline vector<double> Fof(const V&R,int n,int J){vector<double>f(J,0);for(int s=0;s<(int)R.size();s++)if(R[s])for(int j=s;j<J;j++)f[j]+=R[s]*uc(j-s,3*s+8-n);return f;}
