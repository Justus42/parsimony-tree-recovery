// facts for EVERY tree shape S with n leaves and ALL leaf choices, hence (relabelling) for every tree S.   usage: props n doM
#include "tree.hpp"
int main(int c,char**v){int n=atoi(v[1]),doM=atoi(v[2]);ifstream f("shapes"+to_string(n)+".txt");vector<string>P;string s;while(f>>s)P.push_back(s);
 int N=1<<n,F=N-1;vector<vector<ll>>H(P.size());vector<ll>bad(8);
 auto h=[&](int m){ // Steel's numbers from brute force on the caterpillar with m leaves
   string q="ll+";for(int i=2;i<m;i++)q+="l+";if(m==1)q="l";vector<ll>r(m+2);for(int x=0;x<1<<m;x++)r[len1(q,x)]++;return r;};
 auto N0=h(n),N1=h(n-1),N2=h(n-2);
 #pragma omp parallel for schedule(dynamic)
 for(int q=0;q<(int)P.size();q++){auto t=lens(P[q],n);vector<ll>b(8),c0(n+2);
  for(int x=0;x<N;x++){c0[t[x]]++;int pc=__builtin_popcount(x),m=min(pc,n-pc);b[0]+=t[x]!=t[F^x]||t[x]>m||(m>0&&t[x]<1);for(int i=0;i<n;i++)b[1]+=abs(t[x]-t[x^1<<i])>1;}
  b[2]+=c0!=N0;
  for(int i=0;i<n;i++){vector<ll>c1(n+1);for(int x=0;x<N;x++)c1[min(t[x],t[x^1<<i])]++;for(int j=0;j<=n;j++)b[3]+=c1[j]!=2*N1[j];
   for(int l=0;l<i;l++){vector<ll>c2(n);int I=1<<i,L=1<<l;for(int x=0;x<N;x++)if(!(x&I)&&!(x&L)){b[4]+=t[x]+t[x|I|L]>t[x|I]+t[x|L];c2[min({t[x],t[x|I],t[x|L],t[x|I|L]})]++;}
    for(int j=0;j<n;j++)b[5]+=c2[j]!=N2[j];}}
  if(doM)for(ll z=0;z<1ll<<(2*n-2);z++){int b0=0,b1=0;for(int i=0;i<n-1;i++){b0|=(z>>2*i&1)<<i;b1|=(z>>(2*i+1)&1)<<i;}int A=F&~(b0|b1),B=b0&~b1,C=b1&~b0,D=b0&b1; // last leaf in A
    b[6]+=t[A|B]+t[A|C]+t[A|D]<t[A]+t[B]+t[C]+t[D];}
  #pragma omp critical
  for(int j=0;j<8;j++)bad[j]+=b[j];}
 printf("n=%d shapes %zu violations: (a) %lld  one-leaf step %lld  (c) %lld  (d) %lld  (b) %lld  (d2) %lld  (m) ",n,P.size(),bad[0],bad[1],bad[2],bad[3],bad[4],bad[5]);if(doM)printf("%lld\n",bad[6]);else puts("not run");}
