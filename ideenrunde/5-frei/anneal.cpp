// Adversarial search against claim Z: maximise  min over merges D(merged)/D  over pairs on m blocks with
// n = 3k+3 leaves in which no single block explains the difference (T-j != S-j for all j).
// usage: anneal m k seconds seed [obj]   obj 0: best merge, 1: mean of all merges
#include "msg.h"
#include <omp.h>
struct Res{bool ok;double best,mean;ll D;};
static bool commonCherry(const Tree&T,const Tree&S){int m=T.m;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]&&S.nb[i][0]==S.nb[j][0])return true;return false;}
static Res ev(Msg&M,const Tree&T,const Tree&S,const vector<int>&d,int k){int m=T.m;if(commonCherry(T,S))return{false,0,0,0};
  vector<Tree>a(m),b(m);for(int j=0;j<m;j++){a[j]=delleaf(T,j);b[j]=delleaf(S,j);if(same(a[j],b[j]))return{false,0,0,0};}
  ll D=M.one(T,S,d,k);if(D<=0){printf("NONPOSITIVE D=%lld %s %s\n",D,str(T).c_str(),str(S).c_str());fflush(stdout);return{false,0,0,D};}
  double best=1e300,sum=0;vector<signed char>x,y;for(int j=0;j<m;j++){M.cost(a[j],x);M.cost(b[j],y);for(int i=0;i<m;i++)if(i!=j){vector<int>e=d;e[i]+=e[j];e.erase(e.begin()+j);double q=(double)M.gap(x,y,e,k)/D;best=min(best,q);sum+=q;}}
  return{true,best,sum/(m*(m-1)),D};}
static Tree relabel(const Tree&b,int j){int m=b.m;Tree w;w.m=m;memset(w.nb,-1,sizeof w.nb);auto f=[&](int y)->int{if(y<0||y>=m)return y;if(y==m-1)return j;return y>=j?y+1:y;};for(int y=0;y<2*m-2;y++)for(int z=0;z<3;z++)w.nb[f(y)][z]=f(b.nb[y][z]);return w;}
static Tree regraft(const Tree&S,mt19937_64&g){int j=g()%S.m;Tree a=delleaf(S,j);auto e=edges(a);auto x=e[g()%e.size()];return relabel(addleaf(a,x.first,x.second),j);}
int main(int c,char**v){int m=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);int seed=atoi(v[4]);int obj=c>5?atoi(v[5]):0;int n=3*k+3;double gb=0;string gs;ll cnt=0;
  #pragma omp parallel
  {mt19937_64 g(seed*1000+omp_get_thread_num());Msg M(k,n);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
   ll loc=0;while(el()<secs){Tree T=randTree(m,g),S;vector<int>d;Res r;do{S=T;int q=2+g()%4;while(q--)S=regraft(S,g);if(g()%4==0)S=randTree(m,g);d.assign(m,1);for(int q=n-m;q>0;q--)d[g()%m]++;r=ev(M,T,S,d,k);}while(!r.ok);
     double cur=obj?r.mean:r.best,Temp=0.03;int stale=0;while(stale<250&&el()<secs){Tree T2=T,S2=S;auto d2=d;int w=1+g()%2;while(w--){int q=g()%6;if(q<2)S2=regraft(S2,g);else if(q==2)T2=regraft(T2,g);else{int i=g()%m,j=g()%m;if(d2[i]>1){int mv=1+g()%min(2,d2[i]-1);d2[i]-=mv;d2[j]+=mv;}}}
       auto r2=ev(M,T2,S2,d2,k);loc++;if(!r2.ok){stale++;continue;}double nw=obj?r2.mean:r2.best;if(nw>cur||exp((nw-cur)/Temp)>(g()>>11)*0x1p-53){if(nw>cur+1e-9)stale=0;else stale++;T=T2;S=S2;d=d2;cur=nw;}else stale++;Temp*=0.99;
       if(nw>gb)
       #pragma omp critical
       if(nw>gb){gb=nw;gs=str(T2)+" "+str(S2)+" ";for(size_t i=0;i<d2.size();i++)gs+=(i?",":"")+to_string(d2[i]);gs+="  D/2="+to_string(r2.D);}}}
   #pragma omp atomic
   cnt+=loc;}
  printf("m=%d n=%d k=%d obj=%s evals=%lld worst=%.5f  %s\n",m,n,k,obj?"mean":"best",cnt,gb,gs.c_str());}
