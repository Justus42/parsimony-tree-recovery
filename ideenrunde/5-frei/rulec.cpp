// Rule C, complete enumeration over pairs on m blocks (T one per shape, S every tree, no common cherry, all block sizes, sum n),
// no single block explaining the difference.  For every cherry {i,j} of T: rho = min(D(j to i), D(i to j)) / D(T,S).
// usage: rulec m n k
#include "msg.h"
#include <omp.h>
int main(int c,char**v){int m=atoi(v[1]),n=atoi(v[2]),k=atoi(v[3]);auto sh=shapes(m);auto all=allTrees(m);vector<vector<int>>sz;{vector<int>d(m);function<void(int,int)>f=[&](int i,int l){if(i==m-1){d[i]=l;sz.push_back(d);return;}for(int x=1;x<=l-(m-1-i);x++){d[i]=x;f(i+1,l-x);}};f(0,n);}
  ll pairs=0,tests=0,over1=0,over2=0,nonpos=0;double worst=0;string ws;
  #pragma omp parallel
  {Eval E(n);
   #pragma omp for schedule(dynamic,64) collapse(2) reduction(+:pairs,tests,over1,over2,nonpos)
   for(size_t a=0;a<sh.size();a++)for(size_t b=0;b<all.size();b++){const Tree&T=sh[a],&S=all[b];vector<pair<int,int>>ch;bool ok=true;for(int i=0;i<m&&ok;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]){if(S.nb[i][0]==S.nb[j][0]){ok=false;break;}ch.push_back({i,j});}
     if(!ok)continue;vector<Tree>A(m),B(m);for(int j=0;j<m&&ok;j++){A[j]=delleaf(T,j);B[j]=delleaf(S,j);if(same(A[j],B[j]))ok=false;}if(!ok)continue;
     for(auto&d:sz){pairs++;ll D=E.one(T,S,d,k);if(D<=0){nonpos++;continue;}for(auto&q:ch){ll b0=1ll<<60;for(int s=0;s<2;s++){int from=s?q.first:q.second,to=s?q.second:q.first;vector<int>e=d;e[to]+=e[from];e.erase(e.begin()+from);b0=min(b0,E.one(A[from],B[from],e,k));}
       tests++;if(b0>D)over1++;if(b0>2*D)over2++;if((double)b0/D>worst)
       #pragma omp critical
       if((double)b0/D>worst){worst=(double)b0/D;ws=str(T)+" "+str(S)+" ";for(int x:d)ws+=to_string(x)+",";ws+=" cherry "+to_string(q.first)+","+to_string(q.second)+" D/2="+to_string(D);}}}}}
  printf("m=%d n=%d k=%d pairs=%lld cherry tests=%lld  D<=0: %lld  rho>1: %lld  rho>2: %lld  worst rho %.4f  %s\n",m,n,k,pairs,tests,nonpos,over1,over2,worst,ws.c_str());}
