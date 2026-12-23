// smallest D_k over all NNI neighbours S of T (all shapes, n leaves). usage: nni n k
#include "tree.hpp"
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]),N=1<<n;ifstream f("shapes"+to_string(n)+".txt");string s;int g=0;while(f>>s){
 // adjacency
 vector<vector<int>>adj(2*n-1);vector<int>st;int lf=0,nx=n;int ops=0;for(char ch:s){if(ch=='l')st.push_back(lf++);else{int q=st.back();st.pop_back();int r=st.back();st.pop_back();if(++ops==n-1){adj[q].push_back(r);adj[r].push_back(q);}else{int v=nx++;for(int u:{q,r}){adj[v].push_back(u);adj[u].push_back(v);}st.push_back(v);}}}
 int V=2*n-2;auto L=[&](vector<vector<int>>&A){vector<int>ord{n},par(V,-1);for(size_t i=0;i<ord.size();i++)for(int w:A[ord[i]])if(w!=par[ord[i]]){par[w]=ord[i];ord.push_back(w);}
  assert((int)ord.size()==V);vector<u8>u(N);for(int x=0;x<N;x++){int c0[64]={0},c1[64]={0};for(int i=0;i<n;i++)(x>>i&1?c0:c1)[i]=99;for(int i=V-1;i>0;i--){int v=ord[i],p=par[v];c0[p]+=min(c0[v],c1[v]+1);c1[p]+=min(c1[v],c0[v]+1);}u[x]=min(c0[n],c1[n]);}return u;};
 auto t=L(adj);ll mn=1e18;for(int x=n;x<V;x++)for(int y:adj[x])if(y>x)for(int z=0;z<2;z++){auto B=adj;vector<int>X,Y;for(int u:adj[x])if(u!=y)X.push_back(u);for(int u:adj[y])if(u!=x)Y.push_back(u);
  int p=X[0],q=Y[z];replace(B[x].begin(),B[x].end(),p,q);replace(B[y].begin(),B[y].end(),q,p);replace(B[p].begin(),B[p].end(),x,y);replace(B[q].begin(),B[q].end(),y,x);auto u=L(B);ll D=0;for(int i=0;i<N;i++)if(t[i]==k)D+=u[i]-k;mn=min(mn,D);}
 printf("%d:%lld ",g++,mn);}puts("");}
