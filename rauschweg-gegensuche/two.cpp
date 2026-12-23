// For a fixed T: smallest C_2(T,S) over all S within two prune-and-regraft moves of T, floating point.
// usage: two n k T part parts
#include "core.h"
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);
 setup(); hs.resize(n);for(auto&x:hs)x=rng();Tree T=fromstr(v[3]);int part=atoi(v[4]),parts=atoi(v[5]);vector<double>W,LT,LS;what(T,W);lam(T,LT);
 auto key=[&](const Tree&t){vector<array<int,2>>e;vector<u64>h;t.dfs(0,-1,e,h);u64 s=0;for(u64 x:h){x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;s+=x^(x>>32);}return s;};
 auto nb=[&](const Tree&t,vector<Tree>&out){vector<array<int,2>>e,g;vector<u64>h,h2;t.dfs(0,-1,e,h);for(auto[a,b]:e)for(int o=0;o<2;o++){int u=o?b:a,w=o?a:b;if(u<n)continue;Tree X=t;auto pq=X.prune(u,w);
   // edges reachable from pq part
   function<void(int,int)> go=[&](int x,int p){if(x!=pq.first||p!=pq.second)if(p>=0){Tree Y=X;Y.ins(u,w,p,x);out.push_back(Y);}if(x>=n)for(int y:X.a[x])if(y!=p)go(y,x);};
   go(pq.first,pq.second);go(pq.second,pq.first);}};
 auto val=[&](const Tree&S){lam(S,LS);double a=0;for(int i=0;i<n*n;i++)a+=W[i]*(LT[i]-LS[i]);return a;};
 u64 kT=key(T);unordered_set<u64> seen{kT};vector<Tree>N1,o;nb(T,o);for(auto&t:o)if(seen.insert(key(t)).second)N1.push_back(t);
 double best=1e9,b1=1e9;Tree B;long cnt=0;for(auto&t:N1){double x=val(t);if(x<b1)b1=x;if(x<best){best=x;B=t;}}
 double s=0;for(int i=0;i<n;i++)s+=fabs(W[i*n+(i+1)%n]);
 for(size_t i=part;i<N1.size();i+=parts){o.clear();nb(N1[i],o);for(auto&t:o){if(!seen.insert(key(t)).second)continue;cnt++;double x=val(t);if(x<best){best=x;B=t;}}}
 printf("n=%d k=%d one-SPR trees %zu min %.3e, two-SPR %ld min %.3e\n%s\n",n,k,N1.size(),b1/s,cnt,best/s,B.str(0,-1).c_str());}
