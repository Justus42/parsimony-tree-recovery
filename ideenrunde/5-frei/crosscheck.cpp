#include "msg.h"
int main(){mt19937_64 g(3);int bad=0,N=0;for(int r=0;r<400;r++){int m=4+g()%5,n=m+g()%6;Tree T=randTree(m,g),S=randTree(m,g);vector<int>d(m,1);for(int q=n-m;q>0;q--)d[g()%m]++;Eval E(n);Msg M(6,n);for(int k=1;k<=min(6,n/2);k++){N++;if(E.one(T,S,d,k)!=M.one(T,S,d,k))bad++;}}printf("cross-check %d cases, %d mismatches\n",N,bad);}
