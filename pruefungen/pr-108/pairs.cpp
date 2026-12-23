// all labelled trees S with n leaves against every shape T: (e), "at most k" never worse, and smallest D_k(T,S) per T.  usage: pairs n
#include "tree.hpp"
struct Tr{vector<array<int,2>>e;};int n;vector<vector<array<int,2>>>all;
void gen(vector<array<int,2>>e,int l){if(l==n){all.push_back(e);return;}int v=n+l-2;for(size_t i=0;i<e.size();i++){auto f=e;int b=f[i][1];f[i][1]=v;f.push_back({v,b});f.push_back({v,l});gen(f,l+1);}}
int main(int c,char**a){n=atoi(a[1]);gen({{n,0},{n,1},{n,2}},3);int N=1<<n;ifstream f("shapes"+to_string(n)+".txt");vector<string>P;string s;while(f>>s)P.push_back(s);vector<vector<u8>>T;for(auto&p:P)T.push_back(lens(p,n));
 int K=n/2;vector<vector<ll>>mn(P.size(),vector<ll>(K+1,1e18)),am=mn;ll be=0,same=0;
 #pragma omp parallel for schedule(dynamic,64)
 for(size_t q=0;q<all.size();q++){vector<vector<int>>adj(2*n-2);for(auto&e:all[q]){adj[e[0]].push_back(e[1]);adj[e[1]].push_back(e[0]);}vector<u8>u(N);
  vector<int>ord,par(2*n-2,-1);ord.push_back(n);for(size_t i=0;i<ord.size();i++)for(int w:adj[ord[i]])if(w!=par[ord[i]]){par[w]=ord[i];ord.push_back(w);}
  for(int x=0;x<N;x++){int c0[40]={0},c1[40]={0};for(int i=0;i<n;i++)(x>>i&1?c0:c1)[i]=99;for(int i=ord.size()-1;i>0;i--){int v=ord[i],p=par[v];c0[p]+=min(c0[v],c1[v]+1);c1[p]+=min(c1[v],c0[v]+1);}u[x]=min(c0[n],c1[n]);}
  for(size_t g=0;g<T.size();g++){ll D[20]={0},ts=0,d2=0;for(int x=0;x<N;x++){int d=u[x]-T[g][x];D[T[g][x]]+=d;ts-=T[g][x]*d;d2+=d*d;}
   #pragma omp critical
   {if(!d2)same++;else{be+=ts<2||2*ts!=d2;ll R=0;for(int k=1;k<=K;k++){R+=D[k];mn[g][k]=min(mn[g][k],D[k]);am[g][k]=min(am[g][k],R);}}}}}
 printf("n=%d trees S %zu, S=T met %lld times, violations of (e): %lld\n",n,all.size(),same,be);
 for(size_t g=0;g<T.size();g++){printf(" T%zu min D_k:",g);for(int k=1;k<=K;k++)printf(" %lld",mn[g][k]);printf("   min over 'at most k':");for(int k=1;k<=K;k++)printf(" %lld",am[g][k]);puts("");}}
