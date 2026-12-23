// min over g in GL_{n-1}(F2), v, S of sum_{l_T(x)=k}(l_S(gx+v)-k). x in F2^{n-1} (leaf0 colour 0)
#include "lib.hpp"
#include <omp.h>
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]);double secs=atof(v[3]);int near=atoi(v[4]);bool lin=c>5&&atoi(v[5]);ll gb=1e18;string gs;int d=n-1,M=1<<d;map<ll,ll>hist;
#pragma omp parallel
{mt19937 g(177+omp_get_thread_num());auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 vector<uint8_t>a,b;vector<int>im(M);
 while(el()<secs){vector<int>p(n,0),q(n,0);for(int i=2;i<n;i++)p[i]=g()%(2*i-3),q[i]=near?p[i]:g()%(2*i-3);
  lens(mk(n,p),a);lens(mk(n,q),b);vector<int>sph;for(int x=0;x<M;x++)if(a[x]==k)sph.push_back(x);
  vector<int>col(d);for(int i=0;i<d;i++)col[i]=1<<i;int sh=0;
  if(!near)for(int r=0;r<100;r++){int i=g()%d,j=g()%d;if(i!=j)col[i]^=col[j];}
  auto ev=[&](const vector<int>&C,int s){im[0]=s;for(int i=0;i<d;i++)for(int x=0;x<(1<<i);x++)im[x|1<<i]=im[x]^C[i];ll r=0;for(int x:sph)r+=b[im[x]]-k;return r;};
  auto same=[&](){for(int x=0;x<M;x++)if(a[x]!=b[im[x]])return false;return true;};
  ll cv=ev(col,sh);if(cv==0&&same())cv=1e15;double Te=20;int st=0;
  while(st<1500&&el()<secs){auto C=col;int s=sh;int r=g()%6;int i=g()%d,j=g()%d;if(r==0){if(lin)continue;s^=1<<i;} else if(r<4){if(i==j)continue;C[i]^=C[j];} else if(r==4){if(i==j)continue;swap(C[i],C[j]);} else {int y=g()%M; // left transvection: im -> im + <im,y> u with <u,y>=0
      int u=g()%M;if(__builtin_popcount(u&y)&1)continue;for(int&c1:C)if(__builtin_popcount(c1&y)&1)c1^=u;}
   ll e=ev(C,s);if(e==0&&same()){st++;continue;}if(e<cv||exp((cv-e)/Te)*4294967295.0>g()){if(e<cv)st=0;else st++;cv=e;col=C;sh=s;}else st++;Te*=0.998;
   #pragma omp critical
   {if(e<gb){gb=e;gs=str(mk(n,p))+" "+str(mk(n,q))+" v="+to_string(s)+" cols";for(int c1:C)gs+=" "+to_string(c1);}}
  }}}
printf("n=%d k=%d near=%d min %lld  %s\n",n,k,near,gb*2,gs.c_str());}
