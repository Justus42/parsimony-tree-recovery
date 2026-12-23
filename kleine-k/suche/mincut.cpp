// min over labelings s: nodes->{1..L}, |s_x-s_y|<=1 on edges, of sum cost[x][s_x].  Dinic on (x,l).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
struct G{int N;vector<int>head,nxt,to,lv,it;vector<ll>cap;
 void init(int n,size_t m){N=n;head.assign(n,-1);nxt.clear();to.clear();cap.clear();nxt.reserve(m);to.reserve(m);cap.reserve(m);}
 void add(int a,int b,ll c,ll r=0){to.push_back(b);cap.push_back(c);nxt.push_back(head[a]);head[a]=to.size()-1;to.push_back(a);cap.push_back(r);nxt.push_back(head[b]);head[b]=to.size()-1;}
 bool bfs(int s,int t){lv.assign(N,-1);lv[s]=0;vector<int>q;q.reserve(N);q.push_back(s);for(size_t i=0;i<q.size();i++){int u=q[i];for(int e=head[u];e>=0;e=nxt[e])if(cap[e]&&lv[to[e]]<0){lv[to[e]]=lv[u]+1;q.push_back(to[e]);if(to[e]==t)return true;}}return false;}
 ll dfs(int u,int t,ll f){if(u==t)return f;ll r=0;for(int&e=it[u];e>=0;e=nxt[e]){int w=to[e];if(cap[e]&&lv[w]==lv[u]+1){ll d=dfs(w,t,min(f-r,cap[e]));if(d){cap[e]-=d;cap[e^1]+=d;r+=d;if(r==f)return r;}}}lv[u]=-1;return r;}
 ll run(int s,int t){ll F=0;while(bfs(s,t)){it=head;F+=dfs(s,t,LLONG_MAX/4);}return F;}};
extern "C" ll mincut(int n,int L,const ll*cost,ll m,const int*ea,const int*eb,int*out){
  // z(x,l)= [s_x>l], l=1..L-1 ; source side = true. infinite cost = 1e15
  const ll INF=(ll)4e17;G g;auto id=[&](int x,int l){return x*(L-1)+(l-1);};int S=n*(L-1),T=S+1;g.init(S+2,(size_t)2*(n*L+m*2*(L-1))+10);
  ll base=0;
  for(int x=0;x<n;x++){const ll*c=cost+(ll)x*L;ll mn=*min_element(c,c+L);base+=mn;
    // s=j : cut arc j (between z_{j-1}=1 and z_j=0)
    for(int j=1;j<=L;j++){ll w=min(c[j-1]-mn,(ll)1e15);int a=j==1?S:id(x,j-1),b=j==L?T:id(x,j);g.add(a,b,w,j==1||j==L?0:INF);}
  }
  for(ll e=0;e<m;e++){int a=ea[e],b=eb[e];for(int l=2;l<=L-1;l++){g.add(id(a,l),id(b,l-1),INF);g.add(id(b,l),id(a,l-1),INF);}}
  ll F=g.run(S,T);
  for(int x=0;x<n;x++){int s=1;for(int l=1;l<L;l++)if(g.lv[id(x,l)]>=0)s=l+1;out[x]=s;}
  return base+F;}
