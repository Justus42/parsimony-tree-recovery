// Merge table for one given pair.  usage: one "(0,((1,2),3))" "(0,((1,3),2))" "2,2,2,2" k [v]
#include "pairs.h"
#include <omp.h>
static Tree parse(const string&s){ // binary newick rooted, turned into an unrooted tree; labels 0..m-1
  vector<array<int,2>> ch;int pos=0;int m=0;for(size_t i=0;i<s.size();)if(isdigit(s[i])){int x=0;while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0';m=max(m,x+1);}else i++;
  Tree t;t.m=m;memset(t.nb,-1,sizeof t.nb);int nx=m;
  auto add=[&](int a,int b){int k=0;while(t.nb[a][k]>=0)k++;t.nb[a][k]=b;k=0;while(t.nb[b][k]>=0)k++;t.nb[b][k]=a;};
  function<int(bool)> f=[&](bool top)->int{if(s[pos]=='('){pos++;int a=f(0);assert(s[pos]==',');pos++;int b=f(0);assert(s[pos]==')');pos++;if(top){add(a,b);return -1;}int v=nx++;add(v,a);add(v,b);return v;}
    int x=0;while(pos<(int)s.size()&&isdigit(s[pos]))x=x*10+s[pos++]-'0';return x;};
  f(1);assert(nx==2*m-2);return t;}
int main(int c,char**v){Tree T=parse(v[1]),S=parse(v[2]);vector<int>d;{stringstream ss(v[3]);string q;while(getline(ss,q,','))d.push_back(stoi(q));}
  int k=atoi(v[4]);int m=T.m,n=0;for(int x:d)n+=x;assert((int)d.size()==m);
  Eval E0(n);ll D=E0.one(T,S,d,k);vector<vector<ll>>K(m,vector<ll>(m,0));int zero=0;
  #pragma omp parallel
  {Eval E(n);
   #pragma omp for schedule(dynamic)
   for(int j=0;j<m;j++){Tree a=delleaf(T,j),b=delleaf(S,j);if(same(a,b)){
     #pragma omp atomic
     zero++;continue;}for(int i=0;i<m;i++)if(i!=j){vector<int>e=d;e[i]+=e[j];e.erase(e.begin()+j);K[i][j]=E.one(a,b,e,k);}}}
  double sum=0,best=1e300;int bi=0,bj=0,up=0;for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j){sum+=K[i][j];if(K[i][j]>D)up++;if(K[i][j]>0&&K[i][j]<best){best=K[i][j];bi=i;bj=j;}}
  printf("n=%d m=%d k=%d D/2=%lld  mean=%.5f  best=%.5f (block %d to %d)  merges that raise D: %d of %d  zero blocks: %d\n",n,m,k,D,sum/(m*(m-1))/D,best/D,bj,bi,up,m*(m-1),zero);
  if(c>5){for(int i=0;i<m;i++){for(int j=0;j<m;j++)printf("%6.3f ",i==j?0.:(double)K[i][j]/D);puts("");}}}
