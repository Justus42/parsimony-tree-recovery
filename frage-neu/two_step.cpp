// Dreierschritt J2: Delta(T,S) - (1+2z) Delta(T-ij,S-ij) - 2z Delta(T-ijl,S-ijl), cherry {i,j} of T, third leaf l.
// usage: two_step n mode secs seed [c]   mode 0: all S for every shape (n<=9), mode 1: random pairs + SPR descent
#include "../jede-kirsche/trees.h"
typedef long long ll; typedef __int128 LL;
static int KM;
static int cc=3;
struct Ctx{ map<int,Eng> e; vector<ll> D(const Tree&T,const Tree&S){ int n=T.n; if(n<4) return vector<ll>(n/2+1,0); auto&x=e[n]; x.n=n; vector<double> d; x.D(T,S,d); return vector<ll>(d.begin(),d.end()); } };
static LL co(const vector<ll>&G,int k,int a){ LL s=0,c=1; for(int i=0;i<=k&&c;i++){ if(k-i<(int)G.size()) s+=c*G[k-i]; c=c*2*(a-i)/(i+1);} return s; }
static void add(vector<ll>&G,const vector<ll>&d,int sh,ll f){ for(size_t k=0;k<d.size();k++){ if(G.size()<k+sh+1) G.resize(k+sh+1,0); G[k+sh]+=f*d[k]; } }
// leaves by tree distance class to the cherry: depth order in T from the cherry node
static vector<int> order(const Tree&t,int i,int j){ int n=t.n; vector<vector<int>> a(3*n); for(int v=n;v<2*n-2;v++) for(int c:{t.L[v],t.R[v]}){a[v].push_back(c);a[c].push_back(v);} a[0].push_back(t.root);a[t.root].push_back(0);
  vector<int> d(3*n,-1); queue<int> q; q.push(i); d[i]=0; while(!q.empty()){int v=q.front();q.pop(); for(int w:a[v]) if(d[w]<0){d[w]=d[v]+1;q.push(w);} } vector<int> r(n); for(int l=0;l<n;l++) r[l]=(l==i||l==j)?0:d[l]; return r; }
struct Stat{ ll trip=0,tripv=0,noneAll=0,all=0,near=0,noneL=0,avg=0,avgnear=0,tests=0,noCh=0,pairs=0; };
static Stat st; static map<int,ll> byk; static int shown=0;
static double worst=1e9;
static double test(Ctx&c,const Tree&T,const Tree&S,bool pr){ int n=T.n; auto D=c.D(T,S); bool zero=true; for(ll x:D) if(x) zero=false; if(zero) return 1e9; st.pairs++;
  double best=1e9; bool anyCh=false;
  for(auto&ch:cherries(T)){ auto d2=c.D(removeL(T,{ch.i,ch.j}),removeL(S,{ch.i,ch.j})); vector<ll> B; add(B,D,0,1); add(B,d2,0,-1); add(B,d2,1,-2);
    auto o=order(T,ch.i,ch.j); int mn=99; for(int l=0;l<n;l++) if(o[l]) mn=min(mn,o[l]);
    vector<ll> sum(B.size()+2,0),sn=sum; int cnt=0,cn=0; bool okAny=false;
    for(int l=0;l<n;l++) if(o[l]){ auto d3=c.D(removeL(T,{ch.i,ch.j,l}),removeL(S,{ch.i,ch.j,l})); vector<ll> G=B; add(G,d3,1,-2); add(sum,G,0,1); cnt++; if(o[l]==mn){add(sn,G,0,1);cn++;}
      bool bad=false; int bk=0; for(int k=1;k<=KM;k++){ int a=max(0,(3*k+cc-n+1)/2); if(co(G,k,a)<0){bad=true;bk=k;break;} }
      st.tests++; if(o[l]==3) st.trip++; if(bad&&o[l]==3){ st.tripv++; if(pr&&st.tripv<4) printf("triple-viol k=%d T=%s S=%s ch %d %d l %d\n",bk,norm(T).c_str(),norm(S).c_str(),ch.i,ch.j,l);} if(bad){ st.all++; byk[bk]++; if(o[l]==mn){ st.near++; if(pr&&shown++<0) printf("near-viol k=%d T=%s S=%s ch %d %d l %d\n",bk,norm(T).c_str(),norm(S).c_str(),ch.i,ch.j,l);} } else okAny=true; }
    bool b1=false,b2=false; for(int k=1;k<=KM;k++){ int a=max(0,(3*k+cc-n+1)/2); if(co(sum,k,a)<0) b1=true; LL v=co(sn,k,a); if(v<0) b2=true; LL w=co(D,k,a); if(w>0) best=min(best,(double)v/cn/(double)w); }
    if(!okAny) st.noneL++; if(b1) st.avg++; if(b2) st.avgnear++; if(!b2) anyCh=true; }
  if(!anyCh) st.noCh++; return best; }
int main(int ac,char**av){ int n=atoi(av[1]),mode=atoi(av[2]); double secs=atof(av[3]); mt19937 g(atoi(av[4])); if(ac>5) cc=atoi(av[5]); KM=n/2+4; Ctx c; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  if(mode==0){ map<string,int> seen; // sample all S by random until many; exact enumeration by insertion
    set<string> shapes; vector<Tree> Ts; for(int it=0;it<4000;it++){ Tree t=randtree(n,g); auto s=norm(t); // shape key: sorted canonical over all roots
        vector<vector<int>> a(3*n); for(int v=n;v<2*n-2;v++) for(int q:{t.L[v],t.R[v]}){a[v].push_back(q);a[q].push_back(v);} a[0].push_back(t.root);a[t.root].push_back(0);
        function<string(int,int)> f=[&](int v,int p){ vector<string> x; for(int w:a[v]) if(w!=p) x.push_back(f(w,v)); if(x.empty()) return string("x"); sort(x.begin(),x.end()); string r="("; for(auto&y:x) r+=y; return r+")"; }; string b; for(int v=n;v<2*n-2;v++){ string y=f(v,-1); if(b.empty()||y<b) b=y; } if(shapes.insert(b).second) Ts.push_back(t); }
    for(auto&T:Ts){ function<void(Tree&,int,int)> rec=[&](Tree&t,int l,int cn){ if(l==n){ if(el()<secs) worst=min(worst,test(c,T,t,true)); return; } vector<int> nd; for(int v=1;v<l;v++) nd.push_back(v); for(int v=n;v<cn;v++) nd.push_back(v); for(int v:nd){ Tree s=t; s.L[cn]=v; s.R[cn]=l; if(s.root==v) s.root=cn; else for(int w=n;w<cn;w++){ if(s.L[w]==v){s.L[w]=cn;break;} if(s.R[w]==v){s.R[w]=cn;break;} } rec(s,l+1,cn+1);} }; Tree t; t.n=n; t.root=1; rec(t,2,n); }
    printf("shapes %zu finished %d\n",Ts.size(),el()<secs);
  } else { while(el()<secs){ Tree T=randtree(n,g),S=spr(T,g); if(g()%2) S=randtree(n,g); double b=test(c,T,S,true); for(int it=0;it<60&&el()<secs;it++){ Tree T2=T,S2=S; int q=g()%3; if(q!=1) S2=spr(S,g); if(q!=0) T2=spr(T,g); double b2=test(c,T2,S2,true); if(b2<=b){b=b2;T=T2;S=S2;} } worst=min(worst,b);} }
  printf("n=%d c=%d KM=%d pairs %lld tests(ch,l) %lld | viol any l %lld, nearest l %lld | cherries with no good l %lld, avg over l bad %lld, avg over nearest bad %lld | pairs with no good cherry (nearest avg) %lld | min gain ratio %.4f\n",n,cc,KM,st.pairs,st.tests,st.all,st.near,st.noneL,st.avg,st.avgnear,st.noCh,worst);
  printf("pendant triples %lld, violated %lld\nviol by k:",st.trip,st.tripv); for(auto&p:byk) printf(" %d:%lld",p.first,p.second); puts(""); }
