// Search programs for versuche/behauptung-d-mittel.md. T, S live on m blocks (common subtrees) of given sizes, n = 3k + 3 unless stated.
// Heuristic search in floating point: findings are recounted by check_radius.py and check_certificate.py.
//   moves radius  m k n D seconds seed      smallest best gain over all moves of one block onto a split common to S - B and T - B,
//                                           at most D inner nodes away from the true place of B in T
//   moves average weights seconds seed m k  smallest weighted sum of gains; prints local minima "value k T S sizes type:sum ..."
//   moves cherry  m n k z seconds seed      single leaves 0, 1 form a cherry of T, move 0 next to 1 in S:
//                                           smallest gain for characters with at most k changes (z = 0) or for weights z^changes (0 < z < 1)
// Gains are multiplied by n and divided by the total weight of the characters.
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef long long ll;
mt19937_64 rng;
struct Tree{ int m; vector<array<int,3>> adj; // leaves 0..m-1 use adj[0]; internal m..2m-3
};
static Tree fromPar(int m){Tree t;t.m=m;t.adj.assign(2*m-2,{-1,-1,-1});return t;}
void rep(Tree&t,int x,int a,int b){for(int i=0;i<3;i++)if(t.adj[x][i]==a){t.adj[x][i]=b;return;} abort();}
Tree rnd(int m){Tree t=fromPar(m); // stepwise insertion with random labels
  vector<int>p(m);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng); t.adj[p[0]][0]=p[1];t.adj[p[1]][0]=p[0]; int nx=m;
  int style=rng()%3; int last=p[1];
  for(int i=2;i<m;i++){ int x,y; if(style==0&&rng()%4){x=last;y=t.adj[x][0];} else { vector<pair<int,int>>E; for(int a=0;a<2*m-2;a++)for(int j=0;j<3;j++){int b=t.adj[a][j]; if(b>a)E.push_back({a,b});} auto e=E[rng()%E.size()];x=e.first;y=e.second;}
    int c=nx++; rep(t,x,y,c);rep(t,y,x,c);t.adj[c]={x,y,p[i]};t.adj[p[i]][0]=c; last=p[i];}
  return t;}
bool inside(const Tree&t,int v,int p,int q){ if(v==q)return true; for(int w:t.adj[v])if(w>=0&&w!=p&&inside(t,w,v,q))return true; return false;}
// move subtree (v side, p internal) onto edge x-y
bool spr(Tree&t,int v,int p,int x,int y){ if(p<t.m||x==p||y==p||x==v||y==v)return false; int o[2],c=0; for(int w:t.adj[p])if(w!=v)o[c++]=w;
  if(inside(t,v,p,x)||inside(t,v,p,y))return false; if((x==o[0]&&y==o[1])||(x==o[1]&&y==o[0]))return false;
  rep(t,o[0],p,o[1]);rep(t,o[1],p,o[0]); rep(t,x,y,p);rep(t,y,x,p);t.adj[p]={v,x,y};return true;}
bool rspr(Tree&t,bool leaf){ for(int tr=0;tr<50;tr++){int v=leaf?rng()%t.m:rng()%(2*t.m-2); int d=v<t.m?1:3; int p=t.adj[v][rng()%d]; int x=rng()%(2*t.m-2); d=x<t.m?1:3; int y=t.adj[x][rng()%d]; if(spr(t,v,p,x,y))return true;} return false;}
struct Inst{Tree T,S;vector<int>sz;int k;};
// reduce common cherries
bool cherry(const Tree&t,int i,int j){return t.adj[i][0]==t.adj[j][0];}
Tree merge(const Tree&t,int i,int j){ // j removed, i takes place of cherry; relabel
  int p=t.adj[i][0]; int r=-1; for(int w:t.adj[p])if(w!=i&&w!=j)r=w; Tree s=t; rep(s,r,p,i); s.adj[i][0]=r; s.adj[j]={-1,-1,-1}; s.adj[p]={-1,-1,-1};
  int m=t.m; vector<int>id(2*m-2,-1);int c=0; for(int v=0;v<2*m-2;v++)if(v!=j&&v!=p)id[v]=c++; Tree q=fromPar(m-1); for(int v=0;v<2*m-2;v++)if(id[v]>=0)for(int k=0;k<3;k++)q.adj[id[v]][k]=s.adj[v][k]<0?-1:id[s.adj[v][k]]; return q;}
void reduce(Inst&I){ bool ch=true; while(ch&&I.T.m>3){ch=false; int m=I.T.m; for(int i=0;i<m&&!ch;i++)for(int j=i+1;j<m&&!ch;j++)if(cherry(I.T,i,j)&&cherry(I.S,i,j)){I.T=merge(I.T,i,j);I.S=merge(I.S,i,j);I.sz[i]+=I.sz[j];I.sz.erase(I.sz.begin()+j);ch=true;}}}
vector<vector<double>> PX,PY; const int KM=16;
void pre(){PX.assign(80,vector<double>(KM,0));PY=PX;PX[1][0]=PX[2][0]=1;for(int d=3;d<80;d++)for(int j=0;j<KM;j++)PX[d][j]=PX[d-1][j]+(j?2*PX[d-2][j-1]:0);for(int d=2;d<80;d++)for(int j=1;j<KM;j++)PY[d][j]=2*PX[d-1][j-1];}
struct Ctx{ int N; vector<vector<u8>> lf; vector<float> w; double tot; };
void setup(const Inst&I,Ctx&C){ int m=I.T.m; C.lf.assign(m,{});C.w.clear();C.tot=0; vector<int>s(m,0); static const u8 M[3]={1,2,3};
  // recursion over messages with polynomial products truncated
  int k=I.k; function<void(int,vector<double>&)> go=[&](int i,vector<double>&p){ if(i==m){ // cost on T
      function<pair<u8,int>(int,int)> f=[&](int v,int pa)->pair<u8,int>{ if(v<m)return {M[s[v]],0}; u8 r=0;int c=0; bool first=true; for(int q:I.T.adj[v])if(q!=pa){auto a=f(q,v);c+=a.second; if(first){r=a.first;first=false;}else{ if(r&a.first)r&=a.first; else {r|=a.first;c++;}}} return {r,c};};
      auto a=f(I.T.adj[0][0],0); int c=a.second+((a.first&M[s[0]])==0); if(c<=k&&p[k-c]>0){ for(int j=0;j<m;j++)C.lf[j].push_back(M[s[j]]); double x=p[k-c]*(s[0]==0?2:1); C.w.push_back(x);C.tot+=x;} return;}
    for(int q=0;q<3;q++){ if(i==0&&q==1)continue; const auto&P=q<2?PX[I.sz[i]]:PY[I.sz[i]]; vector<double>r(k+1,0);bool nz=false; for(int a=0;a<=k;a++)if(p[a])for(int b=0;a+b<=k;b++)if(P[b]){r[a+b]+=p[a]*P[b];nz=true;} if(!nz)continue; s[i]=q; go(i+1,r);} };
  vector<double>one(k+1,0);one[0]=1;go(0,one); C.N=C.w.size(); }
double G(const Tree&t,const Ctx&C){ static thread_local vector<vector<u8>> buf(64); static thread_local vector<u8> cs; int N=C.N; cs.assign(N,0); int nb=0; u8*c=cs.data();
  function<const u8*(int,int)> f=[&](int v,int p)->const u8*{ if(v<t.m)return C.lf[v].data(); const u8*a=0,*b=0; for(int q:t.adj[v])if(q!=p){ if(!a)a=f(q,v);else b=f(q,v);} int id=nb++; if((int)buf[id].size()<N)buf[id].resize(N+1000); u8*o=buf[id].data(); for(int x=0;x<N;x++){u8 i=a[x]&b[x],z=-(u8)(i==0);o[x]=i|(z&3);c[x]-=z;} return o;};
  const u8*a=f(t.adj[0][0],0),*b=C.lf[0].data(); float r=0; double R=0; for(int x0=0;x0<N;x0+=1024){ r=0; int e=min(N,x0+1024); for(int x=x0;x<e;x++)r+=C.w[x]*(float)(c[x]+(u8)((a[x]&b[x])==0)); R+=r;} return R;}
void dist(const Tree&t,vector<vector<int>>&D){int m=t.m;D.assign(m,vector<int>(m,0)); for(int i=0;i<m;i++){function<void(int,int,int)>g=[&](int v,int p,int d){if(v<m)D[i][v]=d; if(v>=m||p<0)for(int q:t.adj[v])if(q>=0&&q!=p)g(q,v,d+1);};g(i,-1,0);}}
const int DT=4,DS=7; int NF;
int SC(int s){return s==1?0:s==2?1:2;}
// split masks of t with leaf i removed: for every edge (x,y) not touching i's parent, plus joined edge; distance from i's attachment
struct Ed{unsigned m;int x,y,d;};
unsigned lmask(const Tree&t,int v,int p,int i){ if(v<t.m)return v==i?0:1u<<v; unsigned r=0; for(int q:t.adj[v])if(q!=p)r|=lmask(t,q,v,i); return r;}
void edges(const Tree&t,int i,vector<Ed>&E){ E.clear(); int m=t.m;unsigned full=((1u<<m)-1)&~(1u<<i); int ref=i==0?1:0; int p=t.adj[i][0]; int o[2],c=0; for(int w:t.adj[p])if(w!=i)o[c++]=w;
  auto norm=[&](unsigned x){return (x>>ref&1)?full&~x:x;};
  E.push_back({norm(lmask(t,o[0],p,i)),-1,-1,0});
  function<unsigned(int,int,int)> g=[&](int v,int pa,int d)->unsigned{ if(v<m)return 1u<<v; unsigned r=0; for(int q:t.adj[v])if(q!=pa){unsigned z=g(q,v,d+1);E.push_back({norm(z),v,q,d+1});r|=z;} return r;};
  g(o[0],p,0);g(o[1],p,0);}
void feats(const Inst&I,const Ctx&C,vector<double>&F,double*best=0){ int m=I.T.m;F.assign(NF,0);double g=G(I.S,C); double nrm=C.tot; int n=0;for(int x:I.sz)n+=x; if(best)*best=-1e9;
  vector<Ed>A,B; for(int i=0;i<m;i++){ edges(I.T,i,A);edges(I.S,i,B); unsigned full=((1u<<m)-1)&~(1u<<i);
    for(auto&e:B)if(e.d>0)for(auto&f:A)if(e.m==f.m){ Tree q=I.S; if(!spr(q,i,q.adj[i][0],e.x,e.y))abort(); double d=(g-G(q,C))/nrm*n; int cl=3; if(__builtin_popcount(e.m)==1)cl=SC(I.sz[__builtin_ctz(e.m)]); else if(__builtin_popcount(full&~e.m)==1)cl=SC(I.sz[__builtin_ctz(full&~e.m)]);
      F[((min(f.d,DT-1)*DS+min(e.d,DS)-1)*3+SC(I.sz[i]))*4+cl]+=d; if(best)*best=max(*best,d);} } }
string str(const Tree&t){function<string(int,int)>f=[&](int v,int p)->string{if(v<t.m)return to_string(v);string r="(";bool c=false;for(int q:t.adj[v])if(q!=p){if(c)r+=",";r+=f(q,v);c=true;}return r+")";};return "(0,"+f(t.adj[0][0],0)+")";}
// mostly blocks of two leaves and one large block
void sizes(Inst&I,int m,int n){I.sz.assign(m,2);if(rng()%3==0)I.sz[rng()%m]=1;int t=0;for(int x:I.sz)t+=x;while(t>n){int a=rng()%m;if(I.sz[a]>1){I.sz[a]--;t--;}}I.sz[rng()%m]+=n-t;}
double bestgain(const Inst&I,int D){ Ctx C;setup(I,C); int m=I.T.m;double g=G(I.S,C); int n=0;for(int x:I.sz)n+=x; double b=-1e9; vector<Ed>A,B; for(int i=0;i<m;i++){edges(I.T,i,A);edges(I.S,i,B); for(auto&e:B)if(e.d>0)for(auto&f:A)if(e.m==f.m&&f.d<=D){Tree q=I.S; if(!spr(q,i,q.adj[i][0],e.x,e.y))abort(); b=max(b,(g-G(q,C))/C.tot*n);}} return b;}
int main_radius(int ac,char**av){ pre(); int m=atoi(av[1]),k=atoi(av[2]),n=atoi(av[3]),D=atoi(av[4]);double sec=atof(av[5]);rng.seed(atoi(av[6]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double best=1e9;ll cnt=0,bad=0;string bs; while(el()<sec){Inst I;I.k=k;I.T=rnd(m);I.S=I.T;int q=1+rng()%(2*m);for(int i=0;i<q;i++)rspr(I.S,rng()%2);sizes(I,m,n);
  Inst R; auto val=[&](const Inst&J)->double{Inst X=J;reduce(X); if(X.T.m<4)return 1e9; if(X.T.m<m)return 1e8; cnt++;R=X;return bestgain(X,D);};
  double cur=val(I);if(cur>1e7)continue;int fail=0;double Tm=0.3;while(fail<120&&el()<sec&&cur>0){Inst J=I;int w=rng()%10;if(w<6)rspr(J.S,rng()%2);else if(w<8)rspr(J.T,rng()%2);else{int a=rng()%m,b=rng()%m;if(rng()%3)swap(J.sz[a],J.sz[b]);else if(J.sz[a]>1&&a!=b){J.sz[a]--;J.sz[b]++;}else continue;}double v=val(J);Tm*=.985;if(v<cur+ (v<1e7?-Tm*0.2*log((rng()%100000+1)/100001.):0)){if(v>=cur)fail++;else fail=0;cur=v;I=J;}else fail++;}
  if(cur<=1e-9)bad++; if(cur<best){best=cur;val(I);bs="T="+str(R.T)+" S="+str(R.S)+" sz=";for(int x:R.sz)bs+=to_string(x)+",";}}
 printf("m%d k%d n%d D%d best %.5f bad %lld evals %lld  %s\n",m,k,n,D,best,bad,cnt,bs.c_str());return 0;}

int main_average(int ac,char**av){ pre();NF=DT*DS*12; vector<double>th(NF,0);{ifstream f(av[1]);for(auto&x:th)f>>x;} double sec=atof(av[2]);rng.seed(atoi(av[3]));int mmax=atoi(av[4]);int kmax=atoi(av[5]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  ll cnt=0; while(el()<sec){ Inst I;I.k=kmax;int n=3*I.k+3;int m=rng()%2?mmax:4+rng()%(mmax-3); I.T=rnd(m); sizes(I,m,n); 
    I.S=I.T; int q=1+rng()%(2*m); for(int i=0;i<q;i++)rspr(I.S,rng()%2); 
    auto val=[&](const Inst&J,vector<double>&F,Inst&R)->double{R=J;reduce(R);if(R.T.m<4)return 1e9;Ctx C;setup(R,C);feats(R,C,F);double v=0,a=0;for(int i=0;i<NF;i++){v+=th[i]*F[i];a+=th[i]*fabs(F[i]);}cnt++;return v;};
    vector<double>F,F2;Inst R,R2;double cur=val(I,F,R); int fail=0; while(fail<60&&el()<sec){Inst J=I;int w=rng()%10; if(w<7)rspr(J.S,rng()%2);else if(w<8)rspr(J.T,rng()%2);else {int a=rng()%m,b=rng()%m;if(rng()%3)swap(J.sz[a],J.sz[b]);else if(J.sz[a]>1&&a!=b){J.sz[a]--;J.sz[b]++;}else continue;} double v=val(J,F2,R2); if(v<cur){ cur=v;I=J;F=F2;R=R2;fail=0;}else fail++;}
    if(cur<1e8){ printf("%.6g %d %s %s ",cur,I.k,str(R.T).c_str(),str(R.S).c_str());for(size_t i=0;i<R.sz.size();i++)printf("%s%d",i?",":"",R.sz[i]);for(int i=0;i<NF;i++)if(F[i])printf(" %d:%.6g",i,F[i]);puts("");}
  } fprintf(stderr,"%lld evals\n",cnt);return 0;}
// minimise normalized gain of moving leaf i next to j (T-cherry, both size 1) for weight mode: cum (t<=k) or real z
double Z=0; int MODE=0;
void setup2(const Inst&I,Ctx&C){ // via setup per level sum
  if(MODE==0){ // cumulate: polynomial prefix sums
    int m=I.T.m; C.lf.assign(m,{});C.w.clear();C.tot=0; Inst J=I; vector<Ctx> cs; for(int k=0;k<=I.k;k++){J.k=k;Ctx D;setup(J,D); for(int i=0;i<m;i++)C.lf[i].insert(C.lf[i].end(),D.lf[i].begin(),D.lf[i].end()); C.w.insert(C.w.end(),D.w.begin(),D.w.end());C.tot+=D.tot;} C.N=C.w.size(); }
  else { int m=I.T.m; C.lf.assign(m,{});C.w.clear();C.tot=0; static const u8 M[3]={1,2,3}; vector<double>wx(m),wy(m); for(int i=0;i<m;i++){int d=I.sz[i];double a=0,b=1,x=1,y=0; for(int q=1;q<d;q++){double nx=x+y,ny=2*Z*x;x=nx;y=ny;} double s=2*x+y;wx[i]=x/s;wy[i]=y/s;}
    vector<int>s(m,0); function<void(int,double)>go=[&](int i,double p){ if(i==m){ function<pair<u8,int>(int,int)> f=[&](int v,int pa)->pair<u8,int>{ if(v<m)return {M[s[v]],0}; u8 r=0;int c=0; bool first=true; for(int q:I.T.adj[v])if(q!=pa){auto a=f(q,v);c+=a.second; if(first){r=a.first;first=false;}else{ if(r&a.first)r&=a.first; else {r|=a.first;c++;}}} return {r,c};};
        auto a=f(I.T.adj[0][0],0); int c=a.second+((a.first&M[s[0]])==0); double x=p*pow(Z,c); for(int j=0;j<m;j++)C.lf[j].push_back(M[s[j]]);C.w.push_back(x);C.tot+=x;return;}
      for(int q=0;q<3;q++){ if(i==0&&q==1)continue; double pp=q<2?wx[i]:wy[i]; if(pp==0)continue; s[i]=q;go(i+1,p*pp*(i==0?2:1));}}; go(0,1); C.N=C.w.size();}
}
int main_cherry(int ac,char**av){ pre(); int m=atoi(av[1]);int n=atoi(av[2]);int k=atoi(av[3]);Z=atof(av[4]);MODE=Z>0;double sec=atof(av[5]);rng.seed(atoi(av[6]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double best=1e9; ll cnt=0; while(el()<sec){ Inst I;I.k=k;I.T=rnd(m);I.S=rnd(m);I.sz.assign(m,1);int left=n-m;while(left-->0)I.sz[2+rng()%(m-2)]++;
  auto okT=[&](const Tree&t){return cherry(t,0,1);}; if(!okT(I.T)){Tree q=I.T;spr(q,0,q.adj[0][0],1,q.adj[1][0]);I.T=q;} 
  auto val=[&](const Inst&J)->double{ if(!okT(J.T)||cherry(J.S,0,1))return 1e9; cnt++; Ctx C;setup2(J,C);Tree q=J.S;if(!spr(q,0,q.adj[0][0],1,q.adj[1][0]))return 1e9; double g=G(J.S,C)-G(q,C); return g/C.tot*(MODE?1/(1-Z):n);};
  double cur=val(I);int fail=0;double Tm=0.02; while(fail<150&&el()<sec){Inst J=I;int w=rng()%10;if(w<5)rspr(J.S,rng()%2);else if(w<8)rspr(J.T,rng()%2);else{int a=2+rng()%(m-2),b=2+rng()%(m-2);if(J.sz[a]>1&&a!=b){J.sz[a]--;J.sz[b]++;}else continue;} double v=val(J);if(v<cur-1e-9){cur=v;I=J;fail=0;}else if(v<cur+1e-9){I=J;fail++;}else fail++;
   if(cur<best-1e-9){best=cur;}}
  if(cur<=best+1e-9){static double lb=1e9;if(best<lb-1e-9){lb=best;printf("%.6g T=%s S=%s sz=",best,str(I.T).c_str(),str(I.S).c_str());for(int x:I.sz)printf("%d,",x);puts("");fflush(stdout);}}}
 printf("m%d n%d k%d z%g best %.6g evals %lld\n",m,n,k,Z,best,cnt);return 0;}

int main(int ac,char**av){ string a=ac>1?av[1]:""; if(a=="radius"&&ac==8)return main_radius(ac-1,av+1); if(a=="average"&&ac==7)return main_average(ac-1,av+1); if(a=="cherry"&&ac==8)return main_cherry(ac-1,av+1); fprintf(stderr,"see the header of moves.cpp\n");return 1;}
