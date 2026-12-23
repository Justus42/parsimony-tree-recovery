// report: lines "n k T S" -> E, E/Nk, r, and the interpolated zero k* of E_k/N_k in k; e = 3k*-n+3 (counterexample iff e<=0).
#include "lib.h"
#include <iostream>
int main(){int n,k;std::string a,b;while(std::cin>>n>>k>>a>>b){Tree T=parse(a,n),S=parse(b,n);auto x=splits(T),y=splits(S);std::vector<u32>z;std::set_intersection(x.begin(),x.end(),y.begin(),y.end(),std::back_inserter(z));
  double q[2];i64 e0=0,N0=0;double r=0;for(int j=0;j<2;j++){Eng E(T,k+j);i64 e,g;E.eval(S,e,g);q[j]=(double)e/E.Nk();if(!j){e0=e;N0=E.Nk();r=(double)e/(e+2*g);}}
  double ks=k+q[0]/(q[0]-q[1]);printf("n=%d k=%d missing=%d E=%ld Nk=%ld E/Nk=%.6f r=%.6f mean W at k+1=%.6f k*=%.4f e=%.4f\n",n,k,n-3-(int)z.size(),e0,N0,q[0],r,q[1],ks,3*ks-n+3);}}
