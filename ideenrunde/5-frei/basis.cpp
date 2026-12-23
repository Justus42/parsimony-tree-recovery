// Idea F2: signs of q_j in (1+v) * sum_k D_k (v/2)^k (1-v)^(n-2k) for all pairs (T one per shape, S all trees).
#include "pairs.h"
int main(int c,char**v){int n=atoi(v[1]);auto sh=shapes(n);auto all=allTrees(n);map<string,ll>h;map<string,string>ex;Eval E(n);vector<int>d(n,1);
  ll one=0,tot=0;for(auto&T:sh){E.blocks(d);E.run(T,E.ct);for(auto&S:all){E.run(S,E.cs);vector<double>D(n/2+1);bool z=1;for(int k=1;k<=n/2;k++){D[k]=E.gap(k);if(D[k])z=0;}if(z)continue;tot++;
      vector<double>q(n+2,0);for(int k=1;k<=n/2;k++){double b=1;int e=n-2*k;for(int i=0;i<=e;i++){double x=D[k]*pow(.5,k)*b;q[i+k]+=x;q[i+k+1]+=x;b=-b*(e-i)/(i+1);}}
      string s;for(int j=1;2*j<=n+1;j++)s+=fabs(q[j])<1e-9?'0':q[j]>0?'+':'-';h[s]++;if(!ex.count(s))ex[s]=str(T)+" "+str(S);}}
  printf("n=%d pairs=%lld sign patterns of q_1..:\n",n,tot);for(auto&x:h)printf("  %s %lld  %s\n",x.first.c_str(),x.second,x.second<50||h.size()<12?ex[x.first].c_str():"");}
