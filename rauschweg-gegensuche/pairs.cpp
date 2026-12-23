// Annealing on the sign of the pair part C_2 (r -> 0), a = 0, floating point, a hint only.
// usage: pairs n k seconds seed T|- S|- temperature [raw]   (raw: C_2 on a fixed scale, else C_2 / sum of absolute values)
#include "core.h"
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);double sec=atof(v[3]);rng.seed(atoi(v[4]));
 setup(); hs.resize(n);for(auto&x:hs)x=rng();
 Tree T=v[5][0]=='-'?randt():fromstr(v[5]),S=v[6][0]=='-'?T:fromstr(v[6]);
 vector<double>W,LT,LS;bool raw=c>8;auto val=[&](const vector<double>&W,const vector<double>&LT,const vector<double>&LS){double a=0,b=0,s=0;for(int i=0;i<n*n;i++){double d=LT[i]-LS[i];a+=W[i]*d;b+=fabs(W[i]*d);}
  for(int i=0;i<n;i++)s+=fabs(W[i*n+(i+1)%n]);return b<=1e-7*s?9.:raw?a/s:a/b;};
 what(T,W);lam(T,LT);lam(S,LS);double cur=val(W,LT,LS),best=cur;Tree bT=T,bS=S;long ev=0;auto t0=chrono::steady_clock::now();double el=0;
 vector<array<int,2>>e,e2;vector<u64>h,h2;double T0=c>7?atof(v[7]):.02;
 while((el=chrono::duration<double>(chrono::steady_clock::now()-t0).count())<sec){double tmp=T0*pow(.01,el/sec);
  Tree T2=T,S2=S;double u=U();bool chT=false;
  if(u<.55){ // joint move of a common clade to a common edge
   e.clear();h.clear();T2.dfs(0,-1,e,h);e2.clear();h2.clear();S2.dfs(0,-1,e2,h2);unordered_map<u64,int>mp;for(size_t i=0;i<h2.size();i++)mp[h2[i]]=i;
   int j=R(e.size());if(!mp.count(h[j]))continue;int j2=mp[h[j]];if(e[j][0]<n||e2[j2][0]<n)continue;
   auto[u1,v1]=e[j];auto[u2,v2]=e2[j2];T2.prune(u1,v1);S2.prune(u2,v2);e.clear();h.clear();T2.dfs(0,-1,e,h);e2.clear();h2.clear();S2.dfs(0,-1,e2,h2);mp.clear();for(size_t i=0;i<h2.size();i++)mp[h2[i]]=i;
   int g=R(e.size());if(!mp.count(h[g]))continue;int g2=mp[h[g]];T2.ins(u1,v1,e[g][0],e[g][1]);S2.ins(u2,v2,e2[g2][0],e2[g2][1]);chT=true;}
  else{Tree&X=(u<.7?T2:S2);chT=u<.7;e.clear();h.clear();X.dfs(0,-1,e,h);int j=R(e.size());if(e[j][0]<n)continue;auto[u1,v1]=e[j];
    if(U()<.6){ // nni-like: move to neighbouring edge
      auto[p,q]=X.prune(u1,v1);if(U()<.5)swap(p,q);if(p<n)continue;int s=X.slot(p,q);int x=X.a[p][(s+1+R(2))%3];X.ins(u1,v1,p,x);}
    else{X.prune(u1,v1);e.clear();h.clear();X.dfs(0,-1,e,h);int g=R(e.size());X.ins(u1,v1,e[g][0],e[g][1]);}}
  vector<double>W2,LT2,LS2;if(chT){what(T2,W2);lam(T2,LT2);}lam(S2,LS2);double x=val(chT?W2:W,chT?LT2:LT,LS2);ev++;
  if(x<cur||U()<exp((cur-x)/tmp)){T=T2;S=S2;cur=x;if(chT){W.swap(W2);LT.swap(LT2);}LS.swap(LS2);if(x<best){best=x;bT=T;bS=S;}}
 }
 printf("n=%d k=%d best=%.8f evals=%ld\n%s\n%s\n",n,k,best,ev,bT.str(0,-1).c_str(),bS.str(0,-1).c_str());
}
