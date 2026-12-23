// cross n k shard of seconds seed: for each shape T look for trees S that beat T at k+1 (outside the range), then
// descend from there on E at k. Counts local minima of E_k other than T and the smallest E_k, r seen on the way.
#include "lib.h"
#include <ctime>
static bool step(const Eng&E,Tree&S,i64&cur,u64 hT,std::vector<i64>&o){auto m=moves(S);E.scan(S,o,m.size());i64 b=cur;int bi=-1;Tree bt=S;std::vector<std::pair<i64,int>>c;for(size_t i=0;i<m.size();i++)if(o[i]<cur)c.push_back({o[i],(int)i});std::sort(c.begin(),c.end());for(auto&x:c){Tree U=applyMove(S,m[x.second]);if(thash(U)==hT)continue;S=U;cur=x.first;return true;}return false;}
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]),sh=atoi(a[3]),of=atoi(a[4]);double sec=atof(a[5]);std::mt19937 rng(atoi(a[6])*1000+sh);auto TT=shapes(n);std::shuffle(TT.begin(),TT.end(),std::mt19937(atoi(a[6])));
  time_t t0=time(0);long nT=0,win=0,starts=0,stuck=0,bad=0,desc=0;i64 lowHi=1ll<<60,minE=1ll<<60;double minr=9;std::string wr,we;std::vector<i64>o;
  for(size_t ti=sh;time(0)-t0<sec;ti=(ti+of)%TT.size()){const Tree&T=TT[ti];nT++;u64 h=thash(T);Eng E(T,k),F(T,k+1);
    for(int s=0;s<6;s++){Tree S=randomTree(n,rng);if(s<3){S=T;for(int j=0;j<2+4*s;j++){auto m=moves(S);S=applyMove(S,m[rng()%m.size()]);}}if(thash(S)==h)continue;starts++;
      i64 e,g;F.eval(S,e,g);while(step(F,S,e,h,o));lowHi=std::min(lowHi,e);if(e<=0)win++;
      E.eval(S,e,g);desc++;
      while(true){i64 x,q;E.eval(S,x,q);double r=(double)x/(x+2*q);if(r<minr){minr=r;wr=std::to_string(x)+" "+nwk(T)+" "+nwk(S);}if(x<minE){minE=x;we=nwk(T)+" "+nwk(S);}if(x<=0&&bad++<3)printf("HIT n=%d k=%d E=%ld T=%s S=%s\n",n,k,x,nwk(T).c_str(),nwk(S).c_str());
        if(!step(E,S,e,h,o))break;}
      // stopped: is T one step away with lower E (=0)? otherwise S is a deceptive local minimum
      bool toT=false;for(auto&m:moves(S))if(thash(applyMove(S,m))==h){toT=true;break;}if(!toT)stuck++;}
  }
  printf("RESULT n=%d k=%d T=%ld starts=%ld S wins at k+1: %ld (lowest E there %ld) local minima not next to T: %ld E<=0 at k: %ld minE=%ld %s\n   min r=%.5f E=%s\n",n,k,nT,starts,win,lowHi,stuck,bad,minE,we.c_str(),minr,wr.c_str());
}
