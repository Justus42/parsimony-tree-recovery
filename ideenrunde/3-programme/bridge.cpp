// Bridge test: ratio D_{k,2}/D_{k,k+1} (two colours against characters without homoplasy, the latter >= 0 trivially)
// for pairs built from b common blocks at n=3k+3, r=k+1 colours.  Usage: bridge k b seconds seed
#define main blocks_main
#include "blocks.cpp"
#undef main
int main(int c,char**v){ int k=atoi(v[1]),b=atoi(v[2]); double sec=atof(v[3]); int n=3*k+3,rm=k+1; vector<vector<vector<W>>> bw(rm+1);
  for(int r=2;r<=rm;r++){ R=r; memo.clear(); bw[r].assign(3,{}); for(int q=0;q<3;q++){ bw[r][q].push_back({}); for(int s=1;s<=n-b+1;s++) bw[r][q].push_back(shapeW(q,s)); } }
  double t0=omp_get_wtime(),lo=1e18,hi=0; string slo,shi; long cnt_=0;
  #pragma omp parallel
  { mt19937 g(atoi(v[4])*100+omp_get_thread_num()); while(omp_get_wtime()-t0<sec){ Tr T,S; if(b==4){T={{0,1},{2,3},{4,5}};S={{0,2},{1,3},{4,5}};} else {T=rnd(b,g);S=rnd(b,g);} vector<vector<vector<long>>> ct(rm+1); for(int r=2;r<=rm;r++) table(T,S,b,r,ct[r]);
    for(int q=0;q<30;q++){ vector<int> sz(b,1),kd(b); int rest=n-b; while(rest>0){int j=g()%b;int a=min(rest,1+(int)(g()%3));sz[j]+=a;rest-=a;} for(auto&x:kd) x=g()%3; vector<P> D(rm+1); for(int r=2;r<=rm;r++){ vector<const W*> w(b); for(int j=0;j<b;j++) w[j]=&bw[r][kd[j]][sz[j]]; D[r]=diff(ct[r],b,r,w,false); D[r].resize(n+2,0);} 
      int m=k+1; I s=0,bin=1,f=1; for(int j=2;j<=m;j++) f*=j; for(int j=m;j>=2;j--){ s+=((m-j)%2?-1:1)*bin*D[j][k]; bin=bin*j/(m-j+1);} double a=(double)D[2][k]/2,e=(double)(s/f); if(e==0) continue; string d="sizes"; for(int j=0;j<b;j++) d+=" "+to_string(sz[j])+"cbk"[kd[j]]; d+=" T"; for(auto&x:T) d+=" "+to_string(x[0])+"-"+to_string(x[1]); d+=" S"; for(auto&x:S) d+=" "+to_string(x[0])+"-"+to_string(x[1]); d+=" D2="+to_string((long)a)+" Dconv="+to_string((long)e);
      #pragma omp critical
      { cnt_++; if(a/e<lo){lo=a/e;slo=d;} if(a/e>hi){hi=a/e;shi=d;} } } } }
  printf("k=%d n=%d b=%d pairs %ld\n min %.5f %s\n max %.5f %s\n",k,n,b,cnt_,lo,slo.c_str(),hi,shi.c_str()); }
