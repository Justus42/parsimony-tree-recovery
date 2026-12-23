// Rule C in the limit k -> infinity: D is replaced by L = E[(-3t^2+(2n-7)t)(s-t)] over fair colourings (floating point).
// Pairs: a random common scaffold joins common blocks and "sites" (random rooted tree pairs on 3..6 blocks); clades may be doubled.
// usage: limit seconds seed [check]  or  limit seconds seed x maxsites
#include "msg.h"
#include <omp.h>
struct St{double a[9][6];double n;}; // a[3*mT+mS] = moments of 1,t,t^2,d,dt,dt^2 with d=s-t; message 0 = undecided
static inline int J(int a,int b,int&c){c=0;if(a&&b){if(a==b)return a;c=1;return 0;}return a|b;}
static void addm(double*r,const double*p,const double*q,double ct,double cd){ // independent sum plus constants
  double t[6]={p[0]*q[0],p[1]*q[0]+p[0]*q[1],p[2]*q[0]+2*p[1]*q[1]+p[0]*q[2],p[3]*q[0]+p[0]*q[3],p[4]*q[0]+p[3]*q[1]+p[1]*q[3]+p[0]*q[4],p[5]*q[0]+2*p[4]*q[1]+p[3]*q[2]+p[2]*q[3]+2*p[1]*q[4]+p[0]*q[5]};
  double u[6]={t[0],t[1]+ct*t[0],t[2]+2*ct*t[1]+ct*ct*t[0],0,0,0};double v[3]={t[3],t[4]+ct*t[3],t[5]+2*ct*t[4]+ct*ct*t[3]};
  u[3]=v[0]+cd*u[0];u[4]=v[1]+cd*u[1];u[5]=v[2]+cd*u[2];for(int i=0;i<6;i++)r[i]+=u[i];}
static St join(const St&x,const St&y){St r;memset(&r,0,sizeof r);r.n=x.n+y.n;for(int i=0;i<9;i++)if(x.a[i][0]>0)for(int j=0;j<9;j++)if(y.a[j][0]>0){int c,e;int mt=J(i/3,j/3,c),ms=J(i%3,j%3,e);addm(r.a[3*mt+ms],x.a[i],y.a[j],c,e-c);}return r;}
static St blk(int d){St one;memset(&one,0,sizeof one);one.n=1;one.a[4][0]=one.a[8][0]=.5;St r=one;for(int i=1;i<d;i++)r=join(r,one);return r;}
static double L(const St&s){double x=0,y=0;for(int i=0;i<9;i++){x+=s.a[i][5];y+=s.a[i][4];}return -3*x+(2*s.n-7)*y;}
static int BS[9]={1,1,1,2,2,2,3,4,40};
struct Site{vector<int>t,s,d;}; // postfix, -1 = join
static vector<St> B(64);static int MS=4;
static St site(const Site&z){int m=z.d.size();St r;memset(&r,0,sizeof r);for(int x:z.d)r.n+=x;int N=1;for(int i=0;i<m;i++)N*=3;
  for(int q=0;q<N;q++){int y=q,M[8];double w[6]={1,0,0,0,0,0};bool ok=1;for(int i=0;i<m;i++){M[i]=y%3;y/=3;const St&b=B[z.d[i]];const double*p=b.a[4*M[i]];if(p[0]<=0){ok=0;break;}double u[6]={0};addm(u,w,p,0,0);memcpy(w,u,sizeof u);}if(!ok)continue;
    auto run=[&](const vector<int>&c,int&k){int st[16],n=0;k=0;for(int x:c)if(x>=0)st[n++]=M[x];else{int e;st[n-2]=J(st[n-2],st[n-1],e);k+=e;n--;}return st[0];};int a,b;int mt=run(z.t,a),ms=run(z.s,b);double one[6]={1,0,0,0,0,0};addm(r.a[3*mt+ms],w,one,a,b-a);}
  return r;}
static vector<int> regr(const vector<int>&c,int j,int i){ // remove leaf j, hang it next to leaf i
  vector<vector<int>> st;for(int x:c)if(x>=0){if(x==j)st.push_back({});else if(x==i)st.push_back({i,j,-1});else st.push_back({x});}else{auto b=st.back();st.pop_back();auto&a=st.back();if(a.empty())a=b;else if(!b.empty()){a.insert(a.end(),b.begin(),b.end());a.push_back(-1);}}return st[0];}
static vector<pair<int,int>> ch(const vector<int>&c){vector<pair<int,int>>r;for(size_t q=0;q+2<c.size();q++)if(c[q]>=0&&c[q+1]>=0&&c[q+2]==-1)r.push_back({min(c[q],c[q+1]),max(c[q],c[q+1])});return r;}
struct Gen{vector<Site> si;vector<int> cb;vector<int> sc;}; // scaffold postfix: 0..|si|-1 sites, then common blocks, -1 join, -2 doubling
static St whole(const Gen&g,const vector<St>&ss){vector<St>st;for(int x:g.sc)if(x>=0)st.push_back(x<(int)g.si.size()?ss[x]:B[g.cb[x-g.si.size()]]);else if(x==-1){St b=st.back();st.pop_back();st.back()=join(st.back(),b);}else st.back()=join(st.back(),st.back());return st[0];}
typedef mt19937_64 G;
static vector<int> rt(int a,G&g){vector<vector<int>>s;for(int i=0;i<a;i++)s.push_back({i});while(s.size()>1){int i=g()%s.size();auto x=s[i];s.erase(s.begin()+i);auto&y=s[g()%s.size()];y.insert(y.end(),x.begin(),x.end());y.push_back(-1);}return s[0];}
static Site rs(G&g){Site z;int m=3+g()%4;z.t=rt(m,g);z.s=rt(m,g);for(int i=0;i<m;i++)z.d.push_back(BS[g()%9]);return z;}
static vector<int> scaf(int a,G&g){auto s=rt(a,g);if(g()%3==0){int p=g()%(s.size()+1);while(p<(int)s.size()&&0)p++;if(p>0)s.insert(s.begin()+p,-2);}return s;}
static double rho(const Gen&g,double&base,string*w=nullptr){vector<St>ss;for(auto&z:g.si)ss.push_back(site(z));St W=whole(g,ss);base=L(W);if(!(base>1e-9*W.n))return -1;double best=0;
  for(size_t q=0;q<g.si.size();q++){auto cs=ch(g.si[q].s);for(auto&p:ch(g.si[q].t)){if(find(cs.begin(),cs.end(),p)!=cs.end())continue;double mn=1e300;for(int s=0;s<2;s++){Site z=g.si[q];z.s=s?regr(z.s,p.first,p.second):regr(z.s,p.second,p.first);auto s2=ss;s2[q]=site(z);
        // doubled clades contain copies of the site: all copies are changed, so only undoubled sites give a single step
        mn=min(mn,L(whole(g,s2)));}if(mn/base>best)best=mn/base;}}
  return best;}
static string show(const Gen&g){auto f=[](const vector<int>&v){string s;for(int x:v)s+=(x==-1?"*":x==-2?"D":to_string(x))+" ";return s;};string s="scaffold "+f(g.sc)+"| common "+f(g.cb);for(auto&z:g.si)s+="| T "+f(z.t)+" S "+f(z.s)+" sizes "+f(z.d);return s;}
static bool dupHasSite(const Gen&g){vector<int>st;for(int x:g.sc)if(x>=0)st.push_back(x<(int)g.si.size());else if(x==-1){int b=st.back();st.pop_back();st.back()|=b;}else if(st.back())return true;return false;}
int main(int c,char**v){for(int d=1;d<64;d++)B[d]=blk(d);double secs=atof(v[1]);int seed=atoi(v[2]);
  if(c>4)MS=atoi(v[4]);if(c==4){G g(seed);double mx=0,big=0;int N=0,nz=0;for(int q=0;q<200;q++){Site z=rs(g);int n=0;for(auto&x:z.d){x=min(x,2);n+=x;}int m=z.d.size();z.d.push_back(1);z.d.push_back(1);n+=2;auto ext=[&](vector<int>p){p.push_back(m);p.push_back(-1);p.push_back(m+1);p.push_back(-1);return p;};z.t=ext(z.t);z.s=ext(z.s);double a=L(site(z));
      // brute force over all colourings
      double b=0;vector<int>of;for(int i=0;i<m+2;i++)for(int k=0;k<z.d[i];k++)of.push_back(i);for(int x=0;x<(1<<n);x++){auto r=[&](const vector<int>&p){int st[16],h=0,k=0,e;for(int y:p)if(y>=0){int s=0;bool f=1;for(int l=0;l<n;l++)if(of[l]==y){int col=1+(x>>l&1);if(f){s=col;f=0;}else{s=J(s,col,e);k+=e;}}st[h++]=s;}else{st[h-2]=J(st[h-2],st[h-1],e);k+=e;h--;}return k;};int t=r(z.t),s=r(z.s);b+=(-3.*t*t+(2*n-7)*t)*(s-t);}b/=(1<<n);mx=max(mx,fabs(a-b));big=max(big,fabs(b));nz+=b!=0;N++;}printf("check: %d pairs, %d with L != 0 (up to %.3f), largest difference %.2e\n",N,nz,big,mx);return 0;}
  double gb=0;string gs;ll cnt=0;double neg=0;
  #pragma omp parallel
  {G g(seed*100+omp_get_thread_num());auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};ll loc=0;
   while(el()<secs){Gen z;double b,r;do{z=Gen();int a=1+g()%MS,e=g()%6;for(int i=0;i<a;i++)z.si.push_back(rs(g));for(int i=0;i<e;i++)z.cb.push_back(BS[g()%9]);z.sc=scaf(a+e,g);if(dupHasSite(z)){r=-1;continue;}r=rho(z,b);}while(r<0);
     double T=.05;int stale=0;while(stale<300&&el()<secs){Gen y=z;int h=g()%6;if(h==0)y.si[g()%y.si.size()]=rs(g);else if(h==1){auto&q=y.si[g()%y.si.size()];q.s=rt(q.d.size(),g);}else if(h==2){auto&q=y.si[g()%y.si.size()];q.t=rt(q.d.size(),g);}else if(h==3){auto&q=y.si[g()%y.si.size()];q.d[g()%q.d.size()]=BS[g()%9];}else if(h==4&&y.cb.size())y.cb[g()%y.cb.size()]=BS[g()%9];else y.sc=scaf(y.si.size()+y.cb.size(),g);
       if(dupHasSite(y)){stale++;continue;}double b2;double q=rho(y,b2);loc++;if(b2<-1e-7){
         #pragma omp critical
         if(b2<neg){neg=b2;printf("NEGATIVE L=%g %s\n",b2,show(y).c_str());}}
       if(q<0){stale++;continue;}if(q>r||exp((q-r)/T)>(g()>>11)*0x1p-53){if(q>r+1e-9)stale=0;else stale++;z=y;r=q;}else stale++;T*=.985;
       if(q>gb)
       #pragma omp critical
       if(q>gb){gb=q;gs=show(y)+" L="+to_string(b2);}}}
   #pragma omp atomic
   cnt+=loc;}
  printf("limit k->inf: evals=%lld largest rho=%.4f  %s\n",cnt,gb,gs.c_str());}
