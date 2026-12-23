// Strengthened cherry step at order j=0 for large n.  T: cherry {i,j}, neighbour leaf b, big block A (leaves 0..m-1); i=m+1, j=m+2, b=m.
//   dF0 = sum over inner edges e of T of (s(e)-1), minus the same for (T-ij,S-ij);   dQ0 = the same with P_e(wrong), representatives by coin flips.
// Annealing over S (and over A) of dF0/dQ0.   usage: order0 m secs seed shape(0 balanced,1 random,2 triples at the ends) moveT(0/1)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> VI;
struct Tr{ int n; VI p,l,r; int root; }; // rooted binary, leaves 0..n-1, inner n..2n-2
static void order(const Tr&t,VI&o){ o.clear(); VI st={t.root}; while(!st.empty()){ int v=st.back(); st.pop_back(); o.push_back(v); if(v>=t.n){st.push_back(t.l[v]);st.push_back(t.r[v]);} } reverse(o.begin(),o.end()); }
static Tr fresh(int n){ Tr t; t.n=n; t.p.assign(2*n-1,-1); t.l.assign(2*n-1,-1); t.r=t.l; t.root=-1; return t; }
static int build(Tr&t,int a,int b,int&c,int sh,mt19937&g){ if(b-a==1) return a; int m=b-a,q=sh==1?1+g()%(m-1):sh==2?(m==3?2:max(1,(int)lround(m/6.0)*3)):m/2; if(m==2) q=1; int x=build(t,a,a+q,c,sh,g),y=build(t,a+q,b,c,sh,g),v=c++; t.l[v]=x;t.r[v]=y;t.p[x]=t.p[y]=v; return v; }
static bool spr(Tr&t,mt19937&g){ int N=2*t.n-1,x=g()%N; if(x==t.root) return false; int v=t.p[x]; int o=t.l[v]==x?t.r[v]:t.l[v]; int y=g()%N; for(int w=y;w>=0;w=t.p[w]) if(w==x) return false; if(y==v||y==o) return false; int gp=t.p[v]; t.p[o]=gp; if(gp<0) t.root=o; else (t.l[gp]==v?t.l[gp]:t.r[gp])=o; int q=t.p[y]; t.p[v]=q; if(q<0) t.root=v; else (t.l[q]==y?t.l[q]:t.r[q])=v; t.l[v]=y;t.r[v]=x;t.p[y]=v;t.p[x]=v; return true; }
// S unrooted -> rooted at leaf c: adjacency order
struct Rooted{ VI ord,a,b; }; // postorder of nodes, children (or -1); S restricted by treating absent leaves with weight 0
static Rooted reroot(const Tr&s,int c){ int N=2*s.n-1; vector<VI> ad(N); for(int v=s.n;v<N;v++) for(int x:{s.l[v],s.r[v]}){ad[v].push_back(x);ad[x].push_back(v);} int R=s.root; if(ad[R].size()==2){int x=ad[R][0],y=ad[R][1]; for(int&k:ad[x]) if(k==R)k=y; for(int&k:ad[y]) if(k==R)k=x;} Rooted q; q.a.assign(N,-1);q.b=q.a; vector<pair<int,int>> st={{ad[c][0],c}}; while(!st.empty()){auto[v,p]=st.back();st.pop_back();q.ord.push_back(v);int k=0;for(int x:ad[v])if(x!=p){(k++?q.b[v]:q.a[v])=x;st.push_back({x,v});}} reverse(q.ord.begin(),q.ord.end()); return q; }
int m,n; 
struct Val{ double dF,dQ; };
static Val eval(const Tr&A,const Tr&S){ int N=2*n-1,M=2*m-1; int b=m,I=m+1,J=m+2; Rooted R[3]={reroot(S,b),reroot(S,I),reroot(S,J)}; VI oa; order(A,oa); VI dep(M,0); for(int k=M-1;k>=0;k--){int v=oa[k]; dep[v]=v==A.root?1:dep[A.p[v]]+1;}
  // representative distributions
  static vector<vector<float>> mu; mu.assign(M,vector<float>(m,0)); for(int v:oa) if(v<m) mu[v][v]=1; else for(int k=0;k<m;k++) mu[v][k]=.5f*(mu[A.l[v]][k]+mu[A.r[v]][k]);
  auto right=[&](const Rooted&q,int x1,int x2,int d){ static vector<double> A1,A2,A3,A12; A1.assign(N,0);A2=A1;A3=A1;A12=A1; for(int v:q.ord){ if(v<n){ if(v<m){A1[v]=mu[x1][v];A2[v]=mu[x2][v];A3[v]=mu[d][v];} } else { int s=q.a[v],t=q.b[v]; A1[v]=A1[s]+A1[t];A2[v]=A2[s]+A2[t];A3[v]=A3[s]+A3[t]; A12[v]=A12[s]+A12[t]+(A1[s]*A2[t]+A2[s]*A1[t])*(1-0); } }
    // P(lca(x1,x2) strictly below lca with d) = sum over v of P(lca(x1,x2)=v)*(1-A3[v])
    double p=0; for(int v:q.ord) if(v>=n){int s=q.a[v],t=q.b[v]; p+=(A1[s]*A2[t]+A2[s]*A1[t])*(1-A3[v]);} return p; };
  double dQ=0; for(int y=m;y<M;y++) for(int s=0;s<2;s++){ int X=s?A.r[y]:A.l[y],D=s?A.l[y]:A.r[y]; if(X<m) continue; double rb=right(R[0],A.l[X],A.r[X],D),ri=.5*(right(R[1],A.l[X],A.r[X],D)+right(R[2],A.l[X],A.r[X],D)); dQ+=ldexp(rb-ri,-dep[y]); }
  // edges next to the cherry: stem ij|b,A ; and A|b,{ij} (A=(A1,A2) with b and i/j)
  { // stem: quartet i j | b a  : i,j together seen from b against a
    static vector<char> hi,hj; hi.assign(N,0);hj=hi; vector<double> a(N,0); double p=0; for(int v:R[0].ord){ if(v<n){hi[v]=v==I;hj[v]=v==J;a[v]=v<m?mu[A.root][v]:0;} else {int s=R[0].a[v],t=R[0].b[v]; hi[v]=hi[s]|hi[t];hj[v]=hj[s]|hj[t];a[v]=a[s]+a[t]; if(hi[v]&&hj[v]&&!(hi[s]&&hj[s])&&!(hi[t]&&hj[t])) p=1-a[v];} } dQ+=1-p;
    // edge above A: a1 a2 | b, (i or j)
    double w=0; for(int z:{I,J}){ vector<double> A1(N,0),A2(N,0); vector<char> h(N,0); double p2=0; for(int v:R[0].ord){ if(v<n){h[v]=v==z; if(v<m){A1[v]=mu[A.l[A.root]][v];A2[v]=mu[A.r[A.root]][v];}} else {int s=R[0].a[v],t=R[0].b[v]; h[v]=h[s]|h[t];A1[v]=A1[s]+A1[t];A2[v]=A2[s]+A2[t]; if(!h[v]) p2+=A1[s]*A2[t]+A2[s]*A1[t]; } }
       // lca(a1,a2) on an ancestor of z counts as wrong
       w+=.5*(1-p2);} dQ+=w; }
  // parsimony counts
  auto len=[&](const vector<char>&col){ int c=0; static vector<char> f; f.assign(N,0); const Rooted&q=R[0]; for(int v:q.ord){ if(v<n) f[v]=col[v]; else { char x=f[q.a[v]],y=f[q.b[v]]; if(!x||!y) f[v]=x|y; else if(x&y) f[v]=x&y; else {f[v]=x|y;c++;} } } char r=f[q.ord.back()]; if(r&&col[b]&&!(r&col[b])) c++; return c; };
  // col: 1,2 colours, 0 absent
  double dF=0; vector<char> col(N,0); vector<vector<int>> cl(M); for(int v:oa) if(v<m) cl[v]={v}; else {cl[v]=cl[A.l[v]]; cl[v].insert(cl[v].end(),cl[A.r[v]].begin(),cl[A.r[v]].end());}
  for(int v=m;v<M;v++){ fill(col.begin(),col.begin()+n,1); for(int x:cl[v]) col[x]=2; int s=len(col); col[I]=col[J]=0; int s2=v==A.root?1:len(col); dF+=s-s2; } fill(col.begin(),col.begin()+n,1); col[I]=col[J]=2; dF+=len(col)-1; return {dF,dQ}; }
int main(int ac,char**av){ m=atoi(av[1]); double secs=atof(av[2]); mt19937 g(atoi(av[3])); int sh=atoi(av[4]),mv=atoi(av[5]); n=m+3; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double best=1e9; Val bv{0,0}; long cnt=0; int runs=max(1,(int)(secs/20));
  for(int r=0;r<runs;r++){ Tr A=fresh(m); int c=m; A.root=build(A,0,m,c,sh,g); Tr S=fresh(n); // start: T itself perturbed
    { c=n; Tr A2=fresh(n); int root=build(A2,0,m,c,sh==1?0:sh,g); auto jn=[&](int x,int y){int v=c++;A2.l[v]=x;A2.r[v]=y;A2.p[x]=A2.p[y]=v;return v;}; int ij=jn(m+1,m+2); A2.root=jn(jn(root,ij),m); S=A2; }
    for(int k=0;k<10;k++) spr(S,g); auto sc=[&](Val v){ return v.dQ>1e-6? v.dF/v.dQ : 50.; }; Val v=eval(A,S); double cur=sc(v); double t1=el(),t2=secs*(r+1)/runs; while(el()<t2){ Tr S2=S,A2=A; if(mv&&g()%3==0) spr(A2,g); else { spr(S2,g); if(g()%2) spr(S2,g);} Val w=eval(A2,S2); cnt++; double x=sc(w),te=.05*pow((t2-el())/(t2-t1),2)+1e-6; if(x<=cur||exp((cur-x)/te)*4294967295.0>g()){cur=x;S=S2;A=A2;} if(x<best){best=x;bv=w;} } }
  printf("n=%d shape %d moveT %d evals %ld  min dF0/dQ0 %.4f  dF0 %.0f dQ0 %.3f\n",n,sh,mv,cnt,best,bv.dF,bv.dQ); }
