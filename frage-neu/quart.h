// Two versions of a weighted quartet distance.
// (A) coin flips: Q(T,S) = sum over inner edges e of T of  P_e(S|q != T|q) * prod Xhat(block sizes at e),  where q takes one leaf
// from each of the four blocks at e, leaf chosen by fair coin flips down the block.  All series in w up to order KM.
#pragma once
#include "../jede-kirsche/trees.h"
typedef long double ld; typedef vector<ld> VL;
static int KM=40;
static ld ucoef(int e,int k){ // [w^k] u^e
  if(k==0) return 1; ld r=e; for(int i=1;i<k;i++) r*=(3*k+e-2*i); for(int i=1;i<=k;i++) r/=i; return r; }
static VL mulS(const VL&a,const VL&b){ VL r(KM+1,0); for(int i=0;i<=KM;i++) if(a[i]!=0) for(int j=0;i+j<=KM;j++) r[i+j]+=a[i]*b[j]; return r; }
static vector<VL> XH; // Xhat_d
static void initX(int n){ XH.assign(n+2,VL(KM+1,0)); for(int k=0;k<=KM;k++) XH[1][k]=ucoef(1,k); XH[2][0]=1; if(n>=3) XH[3]=XH[1]; for(int d=3;d<=n;d++) for(int k=0;k<=KM;k++) XH[d+1][k]=XH[d-1][k]+(k?2*XH[d-2][k-1]:0); }
static VL Fser(const vector<double>&D,int n){ // D_k, k=0.. ; Delta = 2z(1-z)R
  vector<ld> r; ld c=0; for(size_t k=1;k<D.size();k++){ c+=D[k]/2; r.push_back(c); } VL F(KM+1,0); for(size_t j=0;j<r.size();j++) if(r[j]!=0) for(int K=j;K<=KM;K++) F[K]+=r[j]*ucoef(3*(int)j+8-n,K-j); return F; }
struct UT{ int n; vector<vector<int>> a; UT(const Tree&t):n(t.n),a(2*t.n){ for(int v=n;v<2*n-2;v++) for(int c:{t.L[v],t.R[v]}){a[v].push_back(c);a[c].push_back(v);} a[0].push_back(t.root);a[t.root].push_back(0);} 
  void prob(int v,int p,double w,vector<pair<int,double>>&o)const{ if(v<n){o.push_back({v,w});return;} for(int x:a[v]) if(x!=p) prob(x,v,w/2,o); } 
  vector<vector<int>> dist()const{ vector<vector<int>> d(n,vector<int>(n)); for(int s=0;s<n;s++){ vector<pair<int,int>> st={{s,-1}}; vector<int> dd(2*n,0); while(!st.empty()){ auto[v,p]=st.back(); st.pop_back(); if(v<n) d[s][v]=dd[v]; for(int x:a[v]) if(x!=p){dd[x]=dd[v]+1; st.push_back({x,v});} } } return d; } };
struct QEdge{ vector<pair<int,double>> b[4]; };
static vector<QEdge> qedges(const Tree&T){ UT t(T); vector<QEdge> r; int n=T.n; for(int v=n;v<2*n-2;v++) for(int w:t.a[v]) if(w>v){ QEdge e; int q=0; for(int x:t.a[v]) if(x!=w) t.prob(x,v,1,e.b[q++]); for(int x:t.a[w]) if(x!=v) t.prob(x,w,1,e.b[q++]); r.push_back(e);} return r; }
static double pdis(const QEdge&e,const vector<vector<int>>&d){ double s=0; for(auto&A:e.b[0]) for(auto&B:e.b[1]) for(auto&C:e.b[2]) for(auto&D:e.b[3]){ int x=d[A.first][B.first]+d[C.first][D.first],y=d[A.first][C.first]+d[B.first][D.first]; int z=d[A.first][D.first]+d[B.first][C.first]; if(!(x<y&&x<z)) s+=A.second*B.second*C.second*D.second; } return s; }
static VL Qser(const vector<QEdge>&q,const Tree&S){ auto d=UT(S).dist(); VL r(KM+1,0); for(auto&e:q){ double p=pdis(e,d); if(p==0) continue; VL x=XH[e.b[0].size()]; for(int i=1;i<4;i++) x=mulS(x,XH[e.b[i].size()]); for(int k=0;k<=KM;k++) r[k]+=p*x[k]; } return r; }

// (B) algebraic version, linear in every common block: a leaf represents a block with weight prod (X_sib/2 + Y_sib) along the way down,
//     X_{d+1}=X_d+2zX_{d-1}, Y_d=2zX_{d-1}.  Q = sum_e sum_q weight(q) [S|q != T|q], as series u^{8-n} Q in w.
typedef vector<ld> PZ; // polynomial in z
static PZ mulP(const PZ&a,const PZ&b){ PZ r(a.size()+b.size()-1,0); for(size_t i=0;i<a.size();i++) for(size_t j=0;j<b.size();j++) r[i+j]+=a[i]*b[j]; return r; }
static vector<PZ> XP,HP; // X_d and X_d/2+Y_d
static void initP(int n){ XP={{0},{1},{1}}; for(int d=2;d<=n;d++){ PZ r=XP[d]; PZ&q=XP[d-1]; if(r.size()<q.size()+1) r.resize(q.size()+1,0); for(size_t i=0;i<q.size();i++) r[i+1]+=2*q[i]; XP.push_back(r);} HP.assign(n+1,{}); for(int d=1;d<=n;d++){ PZ r=XP[d]; for(auto&x:r) x/=2; if(d>1){ PZ&q=XP[d-1]; if(r.size()<q.size()+1) r.resize(q.size()+1,0); for(size_t i=0;i<q.size();i++) r[i+1]+=2*q[i]; } HP[d]=r; } }
struct QT{ int a,b,c,d; VL w; };
static vector<QT> qalg(const Tree&T){ UT t(T); int n=T.n; vector<QT> R; function<int(int,int)> sz=[&](int v,int p)->int{ if(v<n) return 1; int s=0; for(int x:t.a[v]) if(x!=p) s+=sz(x,v); return s; };
  function<void(int,int,PZ,vector<pair<int,PZ>>&)> pr=[&](int v,int p,PZ w,vector<pair<int,PZ>>&o){ if(v<n){o.push_back({v,w});return;} int c[2],k=0; for(int x:t.a[v]) if(x!=p) c[k++]=x; pr(c[0],v,mulP(w,HP[sz(c[1],v)]),o); pr(c[1],v,mulP(w,HP[sz(c[0],v)]),o); };
  static map<int,vector<VL>> U; auto&us=U[n]; if(us.empty()||(int)us[0].size()!=KM+1){ us.clear(); for(int j=0;j<=n;j++){ VL x(KM+1,0); for(int k=j;k<=KM;k++) x[k]=ucoef(3*j+8-n,k-j); us.push_back(x);} }
  for(int v=n;v<2*n-2;v++) for(int w:t.a[v]) if(w>v){ vector<pair<int,PZ>> b[4]; int q=0; for(int x:t.a[v]) if(x!=w) pr(x,v,{1},b[q++]); for(int x:t.a[w]) if(x!=v) pr(x,w,{1},b[q++]);
    for(auto&A:b[0]) for(auto&B:b[1]){ PZ ab=mulP(A.second,B.second); for(auto&C:b[2]){ PZ abc=mulP(ab,C.second); for(auto&D:b[3]){ PZ p=mulP(abc,D.second); VL s(KM+1,0); for(size_t j=0;j<p.size();j++) if(p[j]!=0) for(int k=j;k<=KM;k++) s[k]+=p[j]*us[j][k]; R.push_back({A.first,B.first,C.first,D.first,s}); } } } } return R; }
static VL QserB(const vector<QT>&q,const Tree&S){ auto d=UT(S).dist(); VL r(KM+1,0); for(auto&e:q){ int x=d[e.a][e.b]+d[e.c][e.d]; if(!(x<d[e.a][e.c]+d[e.b][e.d])) for(int k=0;k<=KM;k++) r[k]+=e.w[k]; } return r; }
