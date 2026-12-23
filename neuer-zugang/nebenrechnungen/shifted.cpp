// min over S, v of sum_{A_k(T)} (l_S(x^v)-k); anneal. all with leaf0 colour 0 (mod complement)
#include "lib.hpp"
#include <omp.h>
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);ll gb=1e18;string gs;ll gb0=1e18;
#pragma omp parallel
{mt19937 g(77+omp_get_thread_num());auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int M=1<<(n-1);vector<uint8_t>a,b;
 auto ev=[&](const vector<int>&p,const vector<int>&q,int m,bool&triv){lens(mk(n,p),a);lens(mk(n,q),b);ll s=0;triv=true;for(int x=0;x<M;x++){int w=b[x^m];if(w!=a[x])triv=false;if(a[x]==k)s+=w-k;}return s;};
 while(el()<secs){vector<int>p(n,0),q(n,0);for(int i=2;i<n;i++)p[i]=g()%(2*i-3),q[i]=g()%2?p[i]:g()%(2*i-3);int m=g()%M;if(g()%2)m&=g();bool tr;ll cv=ev(p,q,m,tr);if(tr)cv=1e15;double Te=20;int st=0;
  while(st<600&&el()<secs){auto p2=p,q2=q;int m2=m;int r=g()%4;int i=2+g()%(n-2);if(r==0)m2^=1<<(g()%(n-1));else if(r==1)p2[i]=g()%(2*i-3);else if(r==2)q2[i]=g()%(2*i-3);else p2[i]=q2[i]=g()%(2*i-3);
   ll e=ev(p2,q2,m2,tr);if(tr){st++;continue;}if(e<cv||exp((cv-e)/Te)*4294967295.0>g()){if(e<cv)st=0;else st++;cv=e;p=p2;q=q2;m=m2;}else st++;Te*=0.995;
   #pragma omp critical
   {if(e<gb){gb=e;gs=str(mk(n,p2))+" "+str(mk(n,q2))+" v="+bitset<16>(m2).to_string();}}
  }}}
printf("n=%d k=%d min %lld  %s\n",n,k,gb*2,gs.c_str());}
