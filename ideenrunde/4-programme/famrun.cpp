// famrun file shard of: evaluates "name n k T S" lines, one summary line per family
#include "lib.h"
#include <fstream>
int main(int c,char**a){std::ifstream f(a[1]);int sh=atoi(a[2]),of=atoi(a[3]);std::string nm,t,s,lt;int n,k;long i=0;Eng*E=0;struct R{long c=0,bad=0;double r=9;std::string w;};std::map<std::string,R>m;
  while(f>>nm>>n>>k>>t>>s){if(i++%of!=sh)continue;Tree T=parse(t,n),S=parse(s,n);if(thash(T)==thash(S))continue;if(t!=lt){delete E;E=new Eng(T,k);lt=t;}i64 e,g;E->eval(S,e,g);auto&r=m[nm];r.c++;if(e<=0)r.bad++;double q=(double)e/(e+2*g);if(q<r.r){r.r=q;r.w=std::to_string(e)+" "+t+" "+s;}}
  for(auto&x:m)printf("%s n=%d k=%d pairs=%ld E<=0: %ld min r=%.5f E=%s\n",x.first.c_str(),n,k,x.second.c,x.second.bad,x.second.r,x.second.w.c_str());}
