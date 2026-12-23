// Claim Z on pairs one TBR step apart: two caterpillars A (p blocks), B (q blocks), joined by one edge in two ways.
// usage: tbr n k mmin mmax     (blocks have size 1; extra leaves go to one block, all choices, or two blocks)
#include "pairs.h"
#include <omp.h>
// caterpillar edge positions: 0..p-1 = pendant edge of leaf i, p..2p-4 = inner path edges
static string half(int p,int off,int pos){ // rooted at chosen edge -> newick of half
  auto L=[&](int i){return to_string(off+i);};if(p==1)return L(0);if(p==2)return "("+L(0)+","+L(1)+")";
  auto left=[&](int e){string s="("+L(0)+","+L(1)+")";for(int i=2;i<=e;i++)s="("+s+","+L(i)+")";return s;}; // leaves 0..e, e>=1
  auto right=[&](int b){string s="("+L(p-1)+","+L(p-2)+")";for(int i=p-3;i>=b;i--)s="("+s+","+L(i)+")";return s;}; // leaves b..p-1, b<=p-2
  if(pos>=p){int e=pos-p+1;return "("+left(e)+","+right(e+1)+")";} // edge between leaves 0..e and e+1..p-1, e=1..p-3
  int i=pos;string rest;if(i==0||i==1){int o=1-i;rest=p==3?"("+L(o)+","+L(2)+")":"("+L(o)+","+right(2)+")";}
  else if(i>=p-2){int o=i==p-1?p-2:p-1;rest="("+L(o)+","+(p==3?L(0)+string():left(p-3))+")";if(p==3)rest="("+L(0)+","+L(1)+")";}
  else rest="("+(i-1>=1?left(i-1):L(0))+","+(i+1<=p-2?right(i+1):L(p-1))+")";
  return "("+L(i)+","+rest+")";}
static Tree parse(const string&s,int m){int pos=0;Tree t;t.m=m;memset(t.nb,-1,sizeof t.nb);int nx=m;
  auto add=[&](int a,int b){int k=0;while(t.nb[a][k]>=0)k++;t.nb[a][k]=b;k=0;while(t.nb[b][k]>=0)k++;t.nb[b][k]=a;};
  function<int(bool)> f=[&](bool top)->int{if(s[pos]=='('){pos++;int a=f(0);pos++;int b=f(0);pos++;if(top){add(a,b);return -1;}int v=nx++;add(v,a);add(v,b);return v;}int x=0;while(pos<(int)s.size()&&isdigit(s[pos]))x=x*10+s[pos++]-'0';return x;};f(1);return t;}
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]),m0=atoi(v[3]),m1=atoi(v[4]);
  for(int m=m0;m<=m1;m++){struct J{string t,s;};vector<J>js;for(int p=2;p<=m/2;p++){int q=m-p;int ep=p==2?1:2*p-3,eq=q==2?1:2*q-3;auto fix=[&](int P,int e){return P==2?0:e;};
      for(int a=0;a<ep;a++)for(int a2=0;a2<ep;a2++)for(int b=0;b<eq;b++)for(int b2=0;b2<eq;b2++){if(a==a2&&b==b2)continue;js.push_back({"("+half(p,0,fix(p,a))+","+half(q,p,fix(q,b))+")","("+half(p,0,fix(p,a2))+","+half(q,p,fix(q,b2))+")"});}}
    double gw=0;string gs;ll tested=0,bad=0;
    #pragma omp parallel
    {Eval E(n);
     #pragma omp for schedule(dynamic,16)
     for(size_t z=0;z<js.size();z++){Tree T=parse(js[z].t,m),S=parse(js[z].s,m);bool ok=true;for(int i=0;i<m&&ok;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]&&S.nb[i][0]==S.nb[j][0]){ok=false;break;}if(!ok)continue;
       vector<Tree>A(m),B(m);for(int j=0;j<m&&ok;j++){A[j]=delleaf(T,j);B[j]=delleaf(S,j);if(same(A[j],B[j]))ok=false;}if(!ok)continue;
       int ex=n-m;for(int w=0;w<(ex?m:1);w++){vector<int>d(m,1);d[w]+=ex;ll D=E.one(T,S,d,k);ll best=1ll<<60;
         for(int j=0;j<m;j++)for(int i=0;i<m;i++)if(i!=j){if(best<=0.9*D)goto done;vector<int>e=d;e[i]+=e[j];e.erase(e.begin()+j);best=min(best,E.one(A[j],B[j],e,k));}
         done:;double r=(double)best/D;
         #pragma omp critical
         {tested++;if(r>1)bad++;if(r>gw){gw=r;gs=js[z].t+" "+js[z].s+" ";for(int i=0;i<m;i++)gs+=(i?",":"")+to_string(d[i]);gs+=" D/2="+to_string(D);}}}}}
    printf("n=%d k=%d m=%d TBR pairs without single-block explanation: %lld, violations of Z: %lld, worst best-ratio %.5f %s\n",n,k,m,tested,bad,gw,gs.c_str());fflush(stdout);}}
