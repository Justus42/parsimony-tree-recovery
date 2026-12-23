#include "msg.h"
// Every single merge with factor 1/2: fails from n = 30 on (two exchange sites with blocks of two leaves).
// site: (((0,1),2),6) , (((3,4),5),7)
static Tree mk(const char*s,int m){int pos=0;Tree t;t.m=m;memset(t.nb,-1,sizeof t.nb);int nx=m;auto add=[&](int a,int b){int k=0;while(t.nb[a][k]>=0)k++;t.nb[a][k]=b;k=0;while(t.nb[b][k]>=0)k++;t.nb[b][k]=a;};
 function<int(bool)> f=[&](bool top)->int{if(s[pos]=='('){pos++;int a=f(0);pos++;int b=f(0);pos++;if(top){add(a,b);return -1;}int v=nx++;add(v,a);add(v,b);return v;}int x=0;while(isdigit(s[pos]))x=x*10+s[pos++]-'0';return x;};f(1);return t;}
int main(){for(int k:{7,9,11,13}){int n=3*k+3;Msg M(k,n);Tree T=mk("((((0,1),2),6),(((3,4),5),7))",8),S=mk("((((0,2),1),6),(((3,5),4),7))",8);
  for(int a:{1,2,3}){vector<int>d={2,2,2,2,2,2,a,n-12-a};ll D=M.one(T,S,d,k);Tree A=delleaf(T,6),B=delleaf(S,6);vector<int>e={2+a,2,2,2,2,2,n-12-a};ll q=M.one(A,B,e,k);Tree A7=delleaf(T,7),B7=delleaf(S,7);vector<int>e7={2+d[7],2,2,2,2,2,a};printf("n=%d k=%d a=%d D/2=%lld  merge a into site: %.4f  merge big: %.4f\n",n,k,a,D,(double)q/D,(double)M.one(A7,B7,e7,k)/D);}}}
