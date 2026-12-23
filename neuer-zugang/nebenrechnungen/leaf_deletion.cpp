#include "lib.hpp"
#include <omp.h>
int J=40;
struct Ev{double best;int arg;bool eq;double second;};
int PAIRS=0;
Ev ev(const Tr&T,const Tr&S,int n){static thread_local vector<uint8_t>a,b;lens(T,a);lens(S,b);if(a==b)return{0,0,true,0};int M=1<<(n-1);
  // joint weights: Delta for mask
  auto F=[&](int mask){int m=n-__builtin_popcount(mask);V D(n+2,0);
    if(!mask){for(int x=0;x<M;x++)D[a[x]]+=2*(b[x]-a[x]);}
    else if(!(mask&(mask-1))){for(int x=0;x<M;x++)if(!(x&mask)){int p=min(a[x],a[x|mask]),q=min(b[x],b[x|mask]);D[p]+=2*(q-p);}}
    else{int l=mask&-mask,h=mask^l;for(int x=0;x<M;x++)if(!(x&mask)){int p=min(min(a[x],a[x|l]),min(a[x|h],a[x|mask])),q=min(min(b[x],b[x|l]),min(b[x|h],b[x|mask]));D[p]+=2*(q-p);}}
    return Fof(Rof(D),m,J);};
  auto f=F(0);double best=-1e9,sec=-1e9;int arg=0;
  auto tr=[&](int mask){auto h=F(mask);double r=1e9;bool z=true;for(int j=0;j<J;j++)if(fabs(h[j])>1e-9){z=false;if(h[j]>0)r=min(r,f[j]/h[j]);}else if(f[j]<0)r=-1;if(z)return;if(r>best){sec=best;best=r;arg=mask;}else sec=max(sec,r);};
  for(int i=0;i<n-1;i++)tr(1<<i);
  if(PAIRS&&best<1.0001)for(int i=0;i<n-1;i++)for(int j=0;j<i;j++)tr(1<<i|1<<j);
  return{best,arg,false,sec};}
int main(int c,char**v){int n=atoi(v[1]);double secs=atof(v[2]);PAIRS=atoi(v[3]);int seed=atoi(v[4]);
 double gb=1e9;string gs;
 #pragma omp parallel
 {mt19937 g(seed*100+
#ifdef _OPENMP
 omp_get_thread_num()
#endif
 );auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long cnt=0;
 while(el()<secs){vector<int>p(n,0),q(n,0);for(int i=2;i<n;i++)p[i]=g()%(2*i-3),q[i]=g()%(2*i-3);
  if(g()%2){q=p;for(int r=0;r<3;r++){int i=2+g()%(n-2);q[i]=g()%(2*i-3);}}
  auto cur=ev(mk(n,p),mk(n,q),n);double cv=cur.eq?1e9:cur.best;double Temp=0.02;int stale=0;
  while(stale<400&&el()<secs){auto p2=p,q2=q;int w=1+g()%2;while(w--){int i=2+g()%(n-2);int wh=g()%3;if(wh!=1)p2[i]=g()%(2*i-3);if(wh!=0)q2[i]=(wh==2)?p2[i]:g()%(2*i-3);}
   auto e=ev(mk(n,p2),mk(n,q2),n);cnt++;if(e.eq){stale++;continue;}
   if(e.best<cv||exp((cv-e.best)/Temp)*4294967295.0>g()){if(e.best<cv-1e-12)stale=0;else stale++;cv=e.best;p=p2;q=q2;}else stale++;Temp*=0.997;
   if(e.best<gb-1e-12)
   #pragma omp critical
   if(e.best<gb){gb=e.best;gs=str(mk(n,p2))+" "+str(mk(n,q2))+" arg "+to_string(e.arg);}
  }}
  #pragma omp critical
  fprintf(stderr,"%ld ",cnt);
 }
 printf("n=%d pairs=%d min best ratio %.5f  %s\n",n,PAIRS,gb,gs.c_str());}
