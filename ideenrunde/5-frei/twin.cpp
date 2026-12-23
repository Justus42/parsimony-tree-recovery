// Merge test.  For a pair (T,S) on m blocks: move block j to block i in BOTH trees (n and k stay fixed).
// Claim Z: some merge with T-j != S-j does not increase D_k.  usage: twin m n k [samples seed]
#include "pairs.h"
int main(int c,char**v){int m=atoi(v[1]),n=atoi(v[2]),k=atoi(v[3]);ll samp=c>4?atoll(v[4]):0;int seed=c>5?atoi(v[5]):1;
  mt19937_64 g(seed);Eval E(n);auto sh=shapes(m);vector<Tree> all;if(!samp)all=allTrees(m);
  ll tested=0,fail=0,failAll=0;double worst=0;string ws;ll minD=1e18;
  ll zy=0,zyBad=0,cvBad=0;double worstZ=0,wMean=0,wMeanJ=0;string wm;
  auto test=[&](const Tree&T,const Tree&S,const vector<int>&d){
    ll D=E.one(T,S,d,k);minD=min(minD,D);tested++;double best=1e300;int any=0;
    vector<vector<ll>> K(m,vector<ll>(m,-1));
    for(int j=0;j<m;j++){Tree a=delleaf(T,j),b=delleaf(S,j);if(same(a,b))continue;
      for(int i=0;i<m;i++)if(i!=j){vector<int>e=d;e[i]+=e[j];e.erase(e.begin()+j);ll q=E.one(a,b,e,k);K[i][j]=q;any=1;best=min(best,(double)q/D);}}
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(K[i][j]>=0&&K[j][i]>=0){zy++;ll mn=min(K[i][j],K[j][i]);if(mn>D){zyBad++;}if(K[i][j]+K[j][i]>2*D)cvBad++;worstZ=max(worstZ,(double)mn/D);}
    double sum=0;double bj=1e300;for(int j=0;j<m;j++){double sj=0;bool z=0;for(int i=0;i<m;i++)if(i!=j){if(K[i][j]<0)z=1;else sj+=K[i][j];}sum+=sj;if(!z)bj=min(bj,sj/(m-1)/D);}
    double mean=sum/(m*(m-1))/D;if(mean>wMean){wMean=mean;wm=str(T)+" | "+str(S)+" |";for(int x:d)wm+=" "+to_string(x);}if(bj<1e299)wMeanJ=max(wMeanJ,bj);
    if(!any)return;if(best>1)fail++;
    if(best>worst){worst=best;ws=str(T)+" | "+str(S)+" |";for(int x:d)ws+=" "+to_string(x);ws+="  D="+to_string(D);}
  };
  auto cherry=[&](const Tree&T,const Tree&S){for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(T.nb[i][0]==T.nb[j][0]&&S.nb[i][0]==S.nb[j][0])return true;return false;};
  if(!samp){vector<int>d(m);function<void(int,int,const Tree&,const Tree&)> rec=[&](int i,int left,const Tree&T,const Tree&S){if(i==m-1){d[i]=left;test(T,S,d);return;}for(int x=1;x<=left-(m-1-i);x++){d[i]=x;rec(i+1,left-x,T,S);}};
    for(auto&T:sh)for(auto&S:all)if(!cherry(T,S))rec(0,n,T,S);}
  else for(ll q=0;q<samp;){Tree T=sh[g()%sh.size()],S=randTree(m,g);
    // half of the samples: S close to T
    if(g()&1){S=T;int r=1+g()%3;while(r--){int j=1+g()%(m-1);Tree a=delleaf(S,j);auto e=edges(a);auto x=e[g()%e.size()];Tree b=addleaf(a,x.first,x.second);
        // relabel: new leaf m-1 -> j, labels >= j shift up
        Tree w;w.m=m;memset(w.nb,-1,sizeof w.nb);auto f=[&](int y)->int{if(y<0||y>=m)return y;if(y==m-1)return j;return y>=j?y+1:y;};for(int y=0;y<2*m-2;y++)for(int z=0;z<3;z++)w.nb[f(y)][z]=f(b.nb[y][z]);S=w;}}
    if(cherry(T,S)||same(T,S))continue;vector<int>d(m,1);for(int r=n-m;r>0;r--)d[g()%m]++;test(T,S,d);q++;}
  printf("m=%d n=%d k=%d tested=%lld fail(Z)=%lld worst best-ratio=%.4f minD=%lld | pairs(i,j)=%lld min>D:%lld mean>D:%lld worst=%.3f\n   %s\n   mean over all merges/D: worst %.4f (%s); best block j, mean over i: worst %.4f\n",m,n,k,tested,fail,worst,minD,zy,zyBad,cvBad,worstZ,ws.c_str(),wMean,wm.c_str(),wMeanJ);}
