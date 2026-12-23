// Deck step for a leaf set B of T with |B| >= 3:
//   G = Delta(T,S) - (1+2z) * mean_{P in B, |P|=2} Delta(T-P,S-P) - 2z * mean_{Q in B, |Q|=3} Delta(T-Q,S-Q)
// tested: [z^k](1+2z)^a G >= 0 for n+2a >= 3k+c.  B = all leaves (index 0) and every cluster of T (rooted at any edge).
// usage: deck n mode secs seed [c]   mode 0: all S for every shape, 1: random + descent on the B = all value
#include "../jede-kirsche/trees.h"
typedef long long ll; typedef __int128 LL; typedef vector<double> VD;
int n,KM,cc=3; map<int,Eng> E; unordered_map<string,VD> memo;
VD D(const Tree&T,const Tree&S){ int m=T.n; if(m<4) return VD(m/2+1,0.); string key; if(m<=7){ key=norm(T)+"|"+norm(S); auto it=memo.find(key); if(it!=memo.end()) return it->second; } auto&x=E[m]; x.n=m; VD d; x.D(T,S,d); if(m<=7&&memo.size()<4000000) memo[key]=d; return d; }
double co(const VD&G,int k,int a){ double s=0,c=1; for(int i=0;i<=k&&c;i++){ if(k-i<(int)G.size()) s+=c*G[k-i]; c=c*2*(a-i)/(i+1);} return s; }
void add(VD&G,const VD&d,int sh,double f){ if(G.size()<d.size()+sh) G.resize(d.size()+sh,0); for(size_t k=0;k<d.size();k++) G[k+sh]+=f*d[k]; }
set<int> clusters(const Tree&t){ set<int> r; function<int(int)> f=[&](int v)->int{ int m=v<t.n?1<<v:f(t.L[v])|f(t.R[v]); r.insert(m); r.insert(((1<<t.n)-1)^m); return m; }; f(t.root); return r; }
struct St{ ll tests=0,bad=0; double w=1e9; string ex; }; map<int,St> st; // by |B| (n = all)
double test(const Tree&T,const Tree&S,bool allB){ VD d0=D(T,S); bool z=true; for(double x:d0) if(x) z=false; if(z) return 1e9;
  vector<VD> pr(n*n),tr(n*n*n); auto gp=[&](int i,int j)->VD&{ auto&v=pr[i*n+j]; if(v.empty()) v=D(removeL(T,{i,j}),removeL(S,{i,j})); return v; }; auto gt=[&](int i,int j,int l)->VD&{ auto&v=tr[(i*n+j)*n+l]; if(v.empty()) v=D(removeL(T,{i,j,l}),removeL(S,{i,j,l})); return v; };
  set<int> cl; if(allB) cl=clusters(T); cl.insert((1<<n)-1); double res=1e9;
  for(int B:cl){ vector<int> b; for(int i=0;i<n;i++) if(B>>i&1) b.push_back(i); int d=b.size(); if(d<3||(d==n-1)) continue; VD G(n/2+4,0.); add(G,d0,0,1); double np=d*(d-1)/2.,nt=np*(d-2)/3.;
    for(int x=0;x<d;x++) for(int y=x+1;y<d;y++){ auto&v=gp(b[x],b[y]); add(G,v,0,-1/np); add(G,v,1,-2/np); for(int w=y+1;w<d;w++) add(G,gt(b[x],b[y],b[w]),1,-2/nt); }
    auto&s=st[d]; for(int k=1;k<=KM;k++){ int a=max(0,(3*k+cc-n+1)/2); double v=co(G,k,a),u=co(d0,k,a),sc=0; for(int i=0;i<=k;i++) sc+=fabs(co(d0,i,a)); s.tests++; if(v<-1e-9*(1+sc)){ s.bad++; } double q=u>0?v/u:9; if(q<s.w-1e-12){ s.w=q; s.ex="k="+to_string(k)+" a="+to_string(a)+" "+to_string(v)+"/"+to_string(u)+" T="+norm(T)+" S="+norm(S); } if(d==n) res=min(res,q); } }
  return res; }
int main(int ac,char**av){ n=atoi(av[1]); int mode=atoi(av[2]); double secs=atof(av[3]); mt19937 g(atoi(av[4])); if(ac>5) cc=atoi(av[5]); KM=n/2+4; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; ll np=0; bool done=true;
  if(mode==0){ set<string> sh; for(int it=0;it<3000;it++){ Tree T=randtree(n,g); vector<vector<int>> a(3*n); for(int v=n;v<2*n-2;v++) for(int q:{T.L[v],T.R[v]}){a[v].push_back(q);a[q].push_back(v);} a[0].push_back(T.root);a[T.root].push_back(0);
      function<string(int,int)> f=[&](int v,int p){ vector<string> x; for(int w:a[v]) if(w!=p) x.push_back(f(w,v)); if(x.empty()) return string("x"); sort(x.begin(),x.end()); string r="("; for(auto&y:x) r+=y; return r+")"; }; string b; for(int v=n;v<2*n-2;v++){ string y=f(v,-1); if(b.empty()||y<b) b=y; } if(!sh.insert(b).second) continue;
      function<void(Tree&,int,int)> rec=[&](Tree&t,int l,int cn){ if(l==n){ if(el()<secs){ test(T,t,true); np++; } else done=false; return; } vector<int> nd; for(int v=1;v<l;v++) nd.push_back(v); for(int v=n;v<cn;v++) nd.push_back(v); for(int v:nd){ Tree s=t; s.L[cn]=v; s.R[cn]=l; if(s.root==v) s.root=cn; else for(int w=n;w<cn;w++){ if(s.L[w]==v){s.L[w]=cn;break;} if(s.R[w]==v){s.R[w]=cn;break;} } rec(s,l+1,cn+1);} }; Tree t; t.n=n; t.root=1; rec(t,2,n); } }
  else while(el()<secs){ Tree T=randtree(n,g),S=spr(T,g); if(g()%2) S=randtree(n,g); double b=test(T,S,false); np++; for(int it=0;it<50&&el()<secs;it++){ Tree T2=T,S2=S; int q=g()%3; if(q!=1) S2=spr(S,g); if(q!=0) T2=spr(T,g); double b2=test(T2,S2,false); np++; if(b2<=b){b=b2;T=T2;S=S2;} } }
  printf("n=%d c=%d k<=%d pairs %lld complete %d\n",n,cc,KM,np,mode==0&&done); for(auto&p:st) printf("  |B|=%d%s tests %lld violations %lld smallest gain/value %.5f  %s\n",p.first,p.first==n?" (all)":"",p.second.tests,p.second.bad,p.second.w,p.second.ex.c_str()); }
