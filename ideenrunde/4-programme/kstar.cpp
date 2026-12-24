// kstar n k seconds seed [frac]: like anneal, but minimises the interpolated zero k*-k of the mean of l(x,S)-j over A_j(T),
// a = mean at j=k (>0 in the conjecture), b = mean at j=k+1 (<0 for dangerous pairs): v = a/(a-b). Violation iff v<=0.
#define main anneal_main
#include "anneal.cpp"
#undef main
struct Two{Eng a,b;Two(const Tree&T,int k,u32 f):a(T,k,f),b(T,k+1,f){}
  double v(const Tree&S,i64&e)const{i64 x,y,g;a.eval(S,x,g);b.eval(S,y,g);e=x;double p=(double)x/a.Nk(),q=(double)y/b.Nk();if(p<=0)return p;return q<0?p/(p-q):1+std::min(5.,q/p);}};
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]);double sec=atof(a[3]);rng.seed(atoi(a[4]));u32 fr=c>5?atoi(a[5]):1;time_t t0=time(0);long runs=0,ev=0,bad=0;std::map<int,std::pair<double,std::string>>by;
  auto miss=[&](const Tree&T,const Tree&S){auto x=splits(T),y=splits(S);std::vector<u32>z;std::set_intersection(x.begin(),x.end(),y.begin(),y.end(),std::back_inserter(z));return n-3-(int)z.size();};
  auto rec=[&](const Tree&T,const Tree&S,double v,i64 e){if(e<=0)bad++;int d=miss(T,S);if(!by.count(d)||v<by[d].first)by[d]={v,std::to_string(e)+" "+nwk(T)+" "+nwk(S)};};
  while(time(0)-t0<sec){runs++;Tree T=rng()%3?family(n):randomTree(n,rng),S=T;int m=1+rng()%8;while(m--)S=prop(S);if(thash(S)==thash(T))S=nni(S);Two*E=new Two(T,k,fr);i64 e;double cur=E->v(S,e);if(fr==1)rec(T,S,cur,e);
    const int steps=5000;for(int s=0;s<steps&&time(0)-t0<sec;s++){double tmp=.1*std::pow(.003,(double)s/steps);ev++;Tree T2=T,S2=S;Two*F=E;
      if(rng()%40==0){if(rng()%4==0)std::swap(T2,S2);else T2=prop(T);if(thash(T2)==thash(S2))continue;F=new Two(T2,k,fr);}else{S2=prop(S);if(thash(T2)==thash(S2))continue;}
      double v=F->v(S2,e);if(fr==1)rec(T2,S2,v,e);if(v<=cur||U()<std::exp((cur-v)/tmp)){if(F!=E){delete E;E=F;}T=T2;S=S2;cur=v;}else if(F!=E)delete F;}
    delete E;if(fr>1){Two X(T,k,1);double v=X.v(S,e);rec(T,S,v,e);}}
  printf("RESULT kstar n=%d k=%d runs=%ld evals=%ld E<=0: %ld\n",n,k,runs,ev,bad);
  for(auto&x:by)printf("  missing %d: min k*-k %.5f, e=3k*-n+3 = %.5f E=%s\n",x.first,x.second.first,3*(k+x.second.first)-n+3,x.second.second.c_str());}
