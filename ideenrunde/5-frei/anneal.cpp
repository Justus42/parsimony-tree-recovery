// Adversarial search against claim Z: maximise  min over merges D(merged)/D  over pairs on m blocks with
// obj 2: worst single merge, 3/4: merges of the two blocks of a cherry of T (worst/best cherry, better direction).  n = 3k+3 leaves in which no single block explains the difference (T-j != S-j for all j).
// usage: anneal m k seconds seed [obj offset Tstart Sstart sizes]   (n = 3k+3+offset)
//   obj 0: best merge, 1: mean of all merges
#include "msg.h"
#include <omp.h>
struct Res{bool ok;double best,mean;ll D;double mx=0,ch=0,cb=0;};static int OBJ=0;
static bool commonCherry(const Tree&T,const Tree&S){int m=T.m;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]&&S.nb[i][0]==S.nb[j][0])return true;return false;}
static Res ev(Msg&M,Eval*E,const Tree&T,const Tree&S,const vector<int>&d,int k){int m=T.m;if(commonCherry(T,S))return{false,0,0,0};
  vector<Tree>a(m),b(m);for(int j=0;j<m;j++){a[j]=delleaf(T,j);b[j]=delleaf(S,j);if(same(a[j],b[j]))return{false,0,0,0};}
  ll D=E?E->one(T,S,d,k):M.one(T,S,d,k);if(D<=0){printf("NONPOSITIVE D=%lld %s %s\n",D,str(T).c_str(),str(S).c_str());fflush(stdout);return{false,0,0,D};}
  double best=1e300,sum=0,mx=0;static thread_local double Q[64][64];vector<signed char>x,y;for(int j=0;j<m;j++){if(!E){M.cost(a[j],x);M.cost(b[j],y);}for(int i=0;i<m;i++)if(i!=j){vector<int>e=d;e[i]+=e[j];e.erase(e.begin()+j);double q=(double)(E?E->one(a[j],b[j],e,k):M.gap(x,y,e,k))/D;best=min(best,q);sum+=q;mx=max(mx,q);Q[i][j]=q;}}
  double ch=0,cb=1e300;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]){double q=min(Q[i][j],Q[j][i]);ch=max(ch,q);cb=min(cb,q);}
  return{true,best,sum/(m*(m-1)),D,mx,ch,cb};}
static double val(const Res&r){return OBJ==4?r.cb:OBJ==3?r.ch:OBJ==2?r.mx:OBJ?r.mean:r.best;}
static Tree relabel(const Tree&b,int j){int m=b.m;Tree w;w.m=m;memset(w.nb,-1,sizeof w.nb);auto f=[&](int y)->int{if(y<0||y>=m)return y;if(y==m-1)return j;return y>=j?y+1:y;};for(int y=0;y<2*m-2;y++)for(int z=0;z<3;z++)w.nb[f(y)][z]=f(b.nb[y][z]);return w;}
static Tree regraft(const Tree&S,mt19937_64&g){int j=g()%S.m;Tree a=delleaf(S,j);auto e=edges(a);auto x=e[g()%e.size()];return relabel(addleaf(a,x.first,x.second),j);}
static Tree parse(const string&s,int m){int pos=0;Tree t;t.m=m;memset(t.nb,-1,sizeof t.nb);int nx=m;
  auto add=[&](int a,int b){int k=0;while(t.nb[a][k]>=0)k++;t.nb[a][k]=b;k=0;while(t.nb[b][k]>=0)k++;t.nb[b][k]=a;};
  function<int(bool)> f=[&](bool top)->int{if(s[pos]=='('){pos++;int a=f(0);pos++;int b=f(0);pos++;if(top){add(a,b);return -1;}int v=nx++;add(v,a);add(v,b);return v;}int x=0;while(pos<(int)s.size()&&isdigit(s[pos]))x=x*10+s[pos++]-'0';return x;};f(1);return t;}
int main(int c,char**v){int m=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);int seed=atoi(v[4]);int obj=c>5?atoi(v[5]):0;int n=3*k+3+(c>6?atoi(v[6]):0);OBJ=obj;double gb=0;string gs;ll cnt=0;
  #pragma omp parallel
  {mt19937_64 g(seed*1000+omp_get_thread_num());Msg M(k,n);unique_ptr<Eval> E(n<=18?new Eval(n):nullptr);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
   ll loc=0;while(el()<secs){Tree T=randTree(m,g),S;vector<int>d;Res r;do{S=T;int q=2+g()%4;while(q--)S=regraft(S,g);if(g()%4==0)S=randTree(m,g);d.assign(m,1);for(int q=n-m;q>0;q--)d[g()%m]++;r=ev(M,E.get(),T,S,d,k);}while(!r.ok);
     double cur=val(r),Temp=0.03;int stale=0;if(c>9&&g()%4){Tree T1=parse(v[7],m),S1=parse(v[8],m);vector<int>d1;stringstream ss(v[9]);string q;while(getline(ss,q,','))d1.push_back(stoi(q));auto r1=ev(M,E.get(),T1,S1,d1,k);if(r1.ok){T=T1;S=S1;d=d1;cur=val(r1);Temp=0.004;}}while(stale<250&&el()<secs){Tree T2=T,S2=S;auto d2=d;int w=1+g()%2;while(w--){int q=g()%6;if(q<2)S2=regraft(S2,g);else if(q==2)T2=regraft(T2,g);else{int i=g()%m,j=g()%m;if(d2[i]>1){int mv=1+g()%min(2,d2[i]-1);d2[i]-=mv;d2[j]+=mv;}}}
       auto r2=ev(M,E.get(),T2,S2,d2,k);loc++;if(!r2.ok){stale++;continue;}double nw=val(r2);if(nw>cur||exp((nw-cur)/Temp)>(g()>>11)*0x1p-53){if(nw>cur+1e-9)stale=0;else stale++;T=T2;S=S2;d=d2;cur=nw;}else stale++;Temp*=0.99;
       if(nw>gb)
       #pragma omp critical
       if(nw>gb){gb=nw;gs=str(T2)+" "+str(S2)+" ";for(size_t i=0;i<d2.size();i++)gs+=(i?",":"")+to_string(d2[i]);gs+="  D/2="+to_string(r2.D);}}}
   #pragma omp atomic
   cnt+=loc;}
  printf("m=%d n=%d k=%d obj=%s evals=%lld worst=%.5f  %s\n",m,n,k,obj==4?"best T-cherry":obj==3?"worst T-cherry, better direction":obj==2?"max":obj?"mean":"best",cnt,gb,gs.c_str());}
