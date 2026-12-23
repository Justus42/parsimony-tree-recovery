// Minimum over labellings s: nodes -> {1..L} with |s_x - s_y| <= 1 on edges of sum cost[x][s_x]; returns the value and the
// smallest minimiser.  Dinic, arcs stored contiguously.  Only for the search; the proof uses check_cert.cpp.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
extern "C" ll mincut(int n,int L,const ll*cost,ll m,const int*ea,const int*eb,int*out){
  const ll INF=(ll)4e17;int S=n*(L-1),T=S+1,N=S+2;auto id=[&](int x,int l){return x*(L-1)+(l-1);};
  struct A{int a,b;ll c,r;};vector<A> E;E.reserve((size_t)n*L+m*2*(L-2)+5);ll base=0;
  // skip labels that are forbidden (cost >= 1e8*1e6): they still appear as big finite arcs, as before
  for(int x=0;x<n;x++){const ll*c=cost+(ll)x*L;ll mn=*min_element(c,c+L);base+=mn;
    for(int j=1;j<=L;j++){ll w=min(c[j-1]-mn,(ll)1e15);E.push_back({j==1?S:id(x,j-1),j==L?T:id(x,j),w,j==1||j==L?0:INF});}}
  for(ll e=0;e<m;e++){int a=ea[e],b=eb[e];for(int l=2;l<=L-1;l++){E.push_back({id(a,l),id(b,l-1),INF,0});E.push_back({id(b,l),id(a,l-1),INF,0});}}
  vector<int> st(N+1,0);for(auto&e:E){st[e.a+1]++;st[e.b+1]++;}for(int i=0;i<N;i++)st[i+1]+=st[i];
  struct R{ll c;int to,rv;};vector<R> g(E.size()*2);vector<int> p(st.begin(),st.end()-1);
  for(auto&e:E){int i=p[e.a]++,j=p[e.b]++;g[i]={e.c,e.b,j};g[j]={e.r,e.a,i};}
  vector<A>().swap(E);
  vector<int> lv(N),it(N),q(N),path;ll F=0;
  while(true){
    // levels from the sink, stop at the source
    fill(lv.begin(),lv.end(),-1);lv[T]=0;int h=0,t=0;q[t++]=T;bool ok=false;
    while(h<t&&!ok){int u=q[h++];for(int i=st[u];i<st[u+1];i++){int v=g[i].to;if(lv[v]<0&&g[g[i].rv].c>0){lv[v]=lv[u]+1;q[t++]=v;if(v==S){ok=true;break;}}}}
    if(!ok)break;
    copy(st.begin(),st.end()-1,it.begin());path.clear();int u=S;
    while(true){
      if(u==T){ll f=INF;for(int i:path)f=min(f,g[i].c);int cut=-1;for(int k=0;k<(int)path.size();k++){int i=path[k];g[i].c-=f;g[g[i].rv].c+=f;if(cut<0&&g[i].c==0)cut=k;}F+=f;
        u=g[g[path[cut]].rv].to;path.resize(cut);continue;}
      int&i=it[u];bool adv=false;for(;i<st[u+1];i++){int v=g[i].to;if(g[i].c>0&&lv[v]>=0&&lv[v]==lv[u]-1){adv=true;break;}}
      if(adv){path.push_back(i);u=g[i].to;}
      else{lv[u]=-1;if(u==S)break;int e=path.back();path.pop_back();u=g[g[e].rv].to;it[u]++;}
    }
  }
  // source side
  vector<char> vis(N,0);int h=0,t=0;q[t++]=S;vis[S]=1;while(h<t){int u=q[h++];for(int i=st[u];i<st[u+1];i++)if(g[i].c>0&&!vis[g[i].to]){vis[g[i].to]=1;q[t++]=g[i].to;}}
  for(int x=0;x<n;x++){int s=1;for(int l=1;l<L;l++)if(vis[id(x,l)])s=l+1;out[x]=s;}
  return base+F;}
