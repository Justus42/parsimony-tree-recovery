#include <bits/stdc++.h>
using namespace std;
struct Tree {
  int b,m,root,total=0;
  vector<int> p,l,r,st,lc;
  Tree(int b,vector<pair<int,int>> const &I):b(b),m(2*b-1),root(m-1),p(m,-1),l(m),r(m),st(m,1),lc(m,0){
    for(int j=0;j<b-1;j++){int t=b+j;tie(l[t],r[t])=I[j];p[l[t]]=p[r[t]]=t;}
  }
  inline void set(int u,int s){
    st[u]=s;
    while(p[u]>=0){u=p[u];int a=st[l[u]],b=st[r[u]],i=a&b;int c=!i;
      total+=c-lc[u];lc[u]=c;int w=i?i:(a|b);if(w==st[u])break;st[u]=w;}
  }
};
long long M[40][40]; int b,n,amb=0;vector<int> a;
void walk(int i,Tree&A,Tree&B,bool reverse){
 if(i<0){M[A.total+amb][B.total+amb]+=1LL<<amb;return;}
 int d=(2*i+1<n)?3:2;
 for(int k=0;k<d;k++){
   int s=reverse?d-k:k+1;
   if(s!=a[i]){amb+=(s==3)-(a[i]==3);a[i]=s;A.set(i,s);B.set(i,s);}
   walk(i-1,A,B,reverse^(k%2));
 }
}
int main(){cin>>n;b=(n+1)/2;vector<pair<int,int>> I(b-1),J(b-1);for(auto&[u,v]:I)cin>>u>>v;for(auto&[u,v]:J)cin>>u>>v;
 Tree A(b,I),B(b,J);a.assign(b,1);walk(b-1,A,B,false);long long sum=0;
 for(int i=0;i<=n/2;i++){for(int j=0;j<=n/2;j++){cout<<M[i][j]<<" ";sum+=M[i][j];}cout<<"\n";}assert(sum==(1LL<<n));}
