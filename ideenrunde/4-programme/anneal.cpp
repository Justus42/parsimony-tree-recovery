// anneal n k seconds seed objective [frac steps]: free search over pairs (T,S), both trees unrestricted.
// objective r: r = E/sum|W| over A_k(T).  objective q: E/sum W^2 (additive for far-apart changes, so fairer).  objective m: E divided by the number of T-splits missing in S.
// Start from random pairs, from S near T, or from family members (caterpillars, cherry chains, bushy halves).
#include "lib.h"
#include <ctime>
#include <cmath>
std::mt19937 rng;
static double U(){return (rng()>>5)/134217728.0;}
static Tree rndMove(const Tree&t){while(true){int q=t.n+rng()%(t.n-2),i=rng()%3;int p=t.nb[q][i];std::vector<Move>m;movesRec(t,t.nb[q][(i+1)%3],q,p,q,m);movesRec(t,t.nb[q][(i+2)%3],q,p,q,m);if(m.empty())continue;return applyMove(t,m[rng()%m.size()]);}}
static Tree nni(const Tree&t){while(true){int v=t.n+rng()%(t.n-2),w=t.nb[v][rng()%3];if(w<t.n)continue;Tree u=t;int a,b;do a=t.nb[v][rng()%3];while(a==w);do b=t.nb[w][rng()%3];while(b==v);u.rep(v,a,b);u.rep(w,b,a);u.rep(a,v,w);u.rep(b,w,v);return u;}}
static Tree swapLeaves(const Tree&t){int i=rng()%t.n,j=rng()%t.n;Tree u=t;int a=t.nb[i][0],b=t.nb[j][0];if(a==b||i==j)return nni(t);u.rep(a,i,j);u.rep(b,j,i);u.nb[i][0]=b;u.nb[j][0]=a;return u;}
static Tree prop(const Tree&t){double x=U();return x<.4?nni(t):x<.7?rndMove(t):swapLeaves(t);}
static std::string rootedRandom(std::vector<std::string>v,int mode){ // mode 0 caterpillar, 1 balanced, 2 random
  while(v.size()>1){size_t i=mode==0?v.size()-1:mode==1?0:rng()%v.size();std::string a=v[i];v.erase(v.begin()+i);size_t j=mode==0?v.size()-1:mode==1?0:rng()%v.size();std::string b=v[j];v.erase(v.begin()+j);v.push_back("("+a+","+b+")");}return v[0];}
static Tree family(int n){std::vector<int>o;for(int i=1;i<n;i++)o.push_back(i);std::shuffle(o.begin(),o.end(),rng);std::vector<std::string>b;int pc=rng()%3;size_t i=0;while(i<o.size()){if(i+1<o.size()&&(pc==0||(pc==1&&rng()%2))){b.push_back("("+std::to_string(o[i])+","+std::to_string(o[i+1])+")");i+=2;}else b.push_back(std::to_string(o[i++]));}
  std::shuffle(b.begin(),b.end(),rng);return parse("(0,"+rootedRandom(b,rng()%3)+")",n);}
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]);double sec=atof(a[3]);rng.seed(atoi(a[4]));char ob=a[5][0];u32 frac=c>6?atoi(a[6]):1;int stepsArg=c>7?atoi(a[7]):0;
  time_t t0=time(0);long ev=0,runs=0,bad=0;double best=1e18;std::string bs;std::map<int,std::pair<double,std::string>>byd;std::map<std::string,double>top;
  FILE*dump=getenv("DUMP")?fopen(getenv("DUMP"),"w"):0;std::unordered_set<u64>dumped; // every distinct pair with E<=0
  auto miss=[&](const Tree&T,const Tree&S){auto x=splits(T),y=splits(S);std::vector<u32>z;std::set_intersection(x.begin(),x.end(),y.begin(),y.end(),std::back_inserter(z));return n-3-(int)z.size();};
  auto val=[&](const Eng&E,const Tree&T,const Tree&S,int d,bool exact){i64 e,g;double r;if(ob=='q'){E.eval2(S,e,g);r=(double)e/g;}else{E.eval(S,e,g);r=(double)e/(e+2*g);}ev++;double v=ob=='m'?(double)e/d:r;
    if(!exact)return v;
    if(e<=0){bad++;if(dump&&dumped.insert(mix(thash(T))^thash(S)).second)fprintf(dump,"%s %s\n",nwk(T).c_str(),nwk(S).c_str());if(bad<=3)printf("HIT n=%d k=%d E=%ld T=%s S=%s\n",n,k,e,nwk(T).c_str(),nwk(S).c_str());}
    auto it=byd.find(d);if(it==byd.end()||r<it->second.first)byd[d]={r,std::to_string(e)+" "+nwk(T)+" "+nwk(S)};return v;};
  while(time(0)-t0<sec){runs++;Tree T=rng()%3?family(n):randomTree(n,rng);Tree S=T;int st=rng()%4;if(st==3)S=randomTree(n,rng);else{int m=1+rng()%(st==0?3:12);while(m--)S=prop(S);}
    if(thash(S)==thash(T))S=nni(S);bool ex=frac==1;Eng*E=new Eng(T,k,frac);int d=miss(T,S);double cur=val(*E,T,S,d,ex),t1=ob!='m'?.05:cur*.3,rb=cur;
    int steps=stepsArg?stepsArg:n<=18?6000:n<=21?3000:900;
    for(int s=0;s<steps&&time(0)-t0<sec;s++){double tmp=t1*std::pow(.003,(double)s/steps);
      if(rng()%(n<=18?40:60)==0){ // move T, or the same move in both trees (relabels common parts), or exchange roles
        Tree T2=T,S2=S;int w=rng()%4;if(w==0)std::swap(T2,S2);else T2=prop(T);if(thash(T2)==thash(S2))continue;Eng*F=new Eng(T2,k,frac);int d2=miss(T2,S2);double v=val(*F,T2,S2,d2,ex);if(v<=cur||U()<std::exp((cur-v)/tmp)){delete E;E=F;T=T2;S=S2;cur=v;d=d2;}else delete F;
      }else{Tree S2=prop(S);if(thash(S2)==thash(T))continue;int d2=miss(T,S2);double v=val(*E,T,S2,d2,ex);if(v<=cur||U()<std::exp((cur-v)/tmp)){S=S2;cur=v;d=d2;}}
      rb=std::min(rb,cur);if(ex&&cur<best){best=cur;bs=nwk(T)+" "+nwk(S);}}
    if(!ex){delete E;E=new Eng(T,k);cur=val(*E,T,S,d,true); // exact finish
      for(int s=0;s<150;s++){Tree S2=prop(S);if(thash(S2)==thash(T))continue;int d2=miss(T,S2);double v=val(*E,T,S2,d2,true);if(v<cur){S=S2;cur=v;d=d2;}}
      if(cur<best){best=cur;bs=nwk(T)+" "+nwk(S);}}
    delete E;}
  printf("RESULT n=%d k=%d obj=%c seed=%s runs=%ld evals=%ld E<=0: %ld best=%.6f %s\n",n,k,ob,a[4],runs,ev,bad,best,bs.c_str());
  for(auto&x:byd)printf("  missing splits %d: min %s %.5f E=%s\n",x.first,ob=='q'?"q":"r",x.second.first,x.second.second.c_str());
}
