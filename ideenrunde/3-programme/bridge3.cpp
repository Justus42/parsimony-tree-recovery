// Bridge ratio q = D_{k,2}/D_{k,k+1} at n=3k+3 for pairs built from b common blocks, exact integers (__int128).
// Uses that both numbers depend only on the block sizes: two-colour block weights (p_m,q_m) and, for characters without
// homoplasy, a_m(j)=C(2m-j-1,j-1) (partitions into j classes) and b_m(j)=a_{m+1}(j)-a_m(j-1) (one marked class at the root).
// Compares the exact minimum over all neighbour pairs (one NNI, all sizes) with a local search over pairs with b blocks.
// Usage: bridge3 b seconds seed n1 n2 ...
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef __int128 I; typedef vector<I> P;
static P mul(const P&a,const P&b,int lim){ P c(lim+1,0); for(int i=0;i<(int)a.size()&&i<=lim;i++) if(a[i]) for(int j=0;j<(int)b.size()&&i+j<=lim;j++) c[i+j]+=a[i]*b[j]; return c; }
static P add(P a,const P&b,int sh=0,I f=1){ if(a.size()<b.size()+sh)a.resize(b.size()+sh,0); for(size_t i=0;i<b.size();i++)a[i+sh]+=f*b[i]; return a; }
static I bin(int n,int k){ if(k<0||k>n) return 0; I r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return r; }
const int L=70; vector<P> pp(L+1),qq(L+1),aa(L+1),bb(L+1);
typedef vector<array<int,2>> Tr;
struct Pair{ int b; vector<vector<array<long,2>>> two; vector<tuple<int,int,int>> conv; }; // two[starmask] = (lT, sum of lS-lT); conv: (mask shared, saved classes, gain)
static Pair prep(int b,const Tr&T,const Tr&S){ Pair p; p.b=b; p.two.resize(1<<b); vector<int> m(3*b); long tot=1; for(int i=0;i<b;i++) tot*=3; vector<map<int,long>> f(1<<b);
  auto run=[&](const Tr&t){ int nx=b,e=0; for(auto&k:t){ int u=m[k[0]]&m[k[1]]; if(!u){u=m[k[0]]|m[k[1]];e++;} m[nx++]=u;} return e; };
  for(long c=0;c<tot;c++){ long q=c; int st=0; for(int i=0;i<b;i++){ m[i]=q%3+1; q/=3; if(m[i]==3) st|=1<<i; } int t=run(T),s=run(S); if(s!=t) f[st][t]+=s-t; }
  for(int i=0;i<(1<<b);i++) for(auto&x:f[i]) if(x.second) p.two[i].push_back({x.first,x.second});
  vector<int> c(b); map<pair<int,int>,int> h; function<void(int,int)> g=[&](int i,int q){ if(i==b){ vector<int> z(q,0); for(int x:c) z[x]++; for(int j=0;j<b;j++) m[j]=1<<c[j]; if(run(T)!=q-1) return; for(int j=0;j<b;j++) m[j]=1<<c[j]; int s=run(S)-(q-1); if(!s) return; int sh=0; for(int j=0;j<b;j++) if(z[c[j]]>1) sh|=1<<j; h[{sh,b-q}]+=s; return; } for(int x=0;x<=q;x++){ c[i]=x; g(i+1,max(q,x+1)); } }; g(0,0);
  for(auto&x:h) p.conv.push_back({x.first.first,x.first.second,x.second}); return p; }
static void vals(const Pair&p,const vector<int>&sz,int k,I&d2,I&dc){ d2=dc=0; for(int s=0;s<(1<<p.b);s++) if(!p.two[s].empty()){ P w{1}; for(int i=0;i<p.b;i++) w=mul(w,(s>>i&1)?qq[sz[i]]:pp[sz[i]],k); for(auto&x:p.two[s]) if(x[0]<=k) d2+=w[k-x[0]]*x[1]; } d2/=2;
  for(auto&[sh,sv,g]:p.conv){ int need=k+1+sv; P w{1}; for(int i=0;i<p.b;i++) w=mul(w,(sh>>i&1)?bb[sz[i]]:aa[sz[i]],need); dc+=w[need]*g; } }
static Tr rnd(int b,mt19937&g){ vector<int> a(b); iota(a.begin(),a.end(),0); Tr t; int nx=b; while(a.size()>1){ int i=g()%a.size(); swap(a[i],a.back()); int x=a.back(); a.pop_back(); int j=g()%a.size(); int y=a[j]; t.push_back({x,y}); a[j]=nx++; } return t; }
int main(int c,char**v){ int b=atoi(v[1]); double sec=atof(v[2]); 
  for(int m=1;m<=L;m++){ if(m==1){pp[1]={1};qq[1]={0};} else { pp[m]=add(pp[m-1],qq[m-1]); qq[m]=add(P{0},pp[m-1],1,2); } aa[m].assign(m+1,0); for(int j=1;j<=m;j++) aa[m][j]=bin(2*m-j-1,j-1); }
  for(int m=1;m<L;m++){ bb[m]=add(aa[m+1],aa[m],1,-1); }
  Pair nni=prep(4,{{0,1},{2,3},{4,5}},{{0,2},{1,3},{4,5}});
  { I x,y; vals(nni,{2,2,2,3},2,x,y); printf("control n=9 (2,2,2,3): D2=%ld Dconv=%ld (expected 1, 10)\n",(long)x,(long)y); vals(nni,{2,2,2,6},3,x,y); printf("control n=12 (2,2,2,6): %ld %ld (expected 4, 108)\n",(long)x,(long)y); }
  for(int a=4;a<c;a++){ int n=atoi(v[a]),k=n/3-1-(getenv("OFF")?atoi(getenv("OFF")):0); // OFF: smaller k, inside the range
    double best=1e30; vector<int> bs; for(int x=1;x<=n;x++)for(int y=x;x+y<=n;y++)for(int z=1;x+y+z<=n;z++){ int w=n-x-y-z; if(w<z) continue; I d,e; vals(nni,{x,y,z,w},k,d,e); double q=(double)d/(double)e; if(q<best){best=q;bs={x,y,z,w};} }
    printf("n=%d k=%d NNI min q=%.6g at %d %d %d %d\n",n,k,best,bs[0],bs[1],bs[2],bs[3]); fflush(stdout);
    double t0=omp_get_wtime(),lo=1e30,lofar=1e30; long cnt=0,neg=0; string d,df;
    #pragma omp parallel
    { mt19937 g(atoi(v[3])*1000+n*17+omp_get_thread_num()); while(omp_get_wtime()-t0<sec/(c-4)){ Tr T=rnd(b,g),S=rnd(b,g); Pair p=prep(b,T,S); if(p.conv.empty()) continue; bool far=true; // far: no split of T in S
        { auto sp=[&](const Tr&t){ set<int> s; vector<int> m(3*b); for(int i=0;i<b;i++)m[i]=1<<i; int nx=b,F=(1<<b)-1; for(auto&x:t){ m[nx]=m[x[0]]|m[x[1]]; int q=m[nx++]; int o=__builtin_popcount(q); if(o>1&&o<b-1) s.insert(q&1?q:F^q);} return s;}; auto A=sp(T),B=sp(S); for(int x:A) if(B.count(x)) far=false; }
        vector<int> sz(b,1); for(int i=0;i<n-b;i++) sz[g()%b]++; double q=1e30; for(int idle=0;idle<60;){ vector<int> s2=sz; int i=g()%b,j=g()%b; int m=1+g()%4; if(g()%5==0){ swap(s2[i],s2[j]); } else { if(s2[i]<=m||i==j){idle++;continue;} s2[i]-=m;s2[j]+=m; } I x,y; vals(p,s2,k,x,y); double w=(double)x/(double)y;
            #pragma omp critical
            { cnt++; if(x<=0) neg++; if(w<lo||(far&&w<lofar)){ string r="sizes"; for(int u:s2) r+=" "+to_string(u); r+=" T"; for(auto&u:T) r+=" "+to_string(u[0])+"-"+to_string(u[1]); r+=" S"; for(auto&u:S) r+=" "+to_string(u[0])+"-"+to_string(u[1]); if(w<lo){lo=w;d=r;} if(far&&w<lofar){lofar=w;df=r;} } }
            if(w<=q){ if(w<q) idle=0; else idle++; q=w; sz=s2; } else idle++; } } }
    printf("   b=%d pairs %ld (D2<=0: %ld) min q/NNI=%.5f, no common split: %.5f\n     %s\n     %s\n",b,cnt,neg,lo/best,lofar/best,d.c_str(),df.c_str()); fflush(stdout); } }
