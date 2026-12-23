// Independent recount, no code shared with lib.h. Reads lines "n k T S" (nested pairs), counts over ALL 2^n colourings.
// l(x,T) = largest number of edge-disjoint paths joining differently coloured leaves (Menger), found by
// augmenting paths in the unit-capacity tree, not by Fitch sets.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <thread>
#include <vector>
struct G{int N=0;std::vector<std::pair<int,int>>ed;std::vector<std::vector<int>>inc;std::vector<int>leafNode;
  G(const std::string&s,int n):leafNode(n,-1){std::vector<int>st;for(size_t i=0;i<s.size();){char c=s[i];
      if(c=='('){st.push_back(N++);if(st.size()>1)ed.push_back({st[st.size()-2],st.back()});i++;}
      else if(c==')'){st.pop_back();i++;}else if(c==','){i++;}
      else{int x=0;while(isdigit(s[i]))x=10*x+s[i++]-'0';leafNode[x]=N;ed.push_back({st.back(),N++});}}
    for(int v:leafNode)if(v<0){puts("missing leaf");exit(1);}
    inc.resize(N);for(size_t e=0;e<ed.size();e++){inc[ed[e].first].push_back(e);inc[ed[e].second].push_back(e);}}
  int flow(unsigned x)const{ // sources: leaves with bit 1, sinks: bit 0; undirected unit edges, flow f in {-1,0,1}
    int n=leafNode.size();signed char f[64]={0},col[64];memset(col,-1,sizeof col);for(int i=0;i<n;i++)col[leafNode[i]]=x>>i&1;
    int total=0;
    while(true){int from[64],q[64],h=0,t=0;for(int v=0;v<N;v++){from[v]=-2;if(col[v]==1){from[v]=-1;q[t++]=v;}}
      int end=-1;while(h<t&&end<0){int v=q[h++];for(int e:inc[v]){bool fw=ed[e].first==v;int w=fw?ed[e].second:ed[e].first;if(from[w]!=-2)continue;if((fw?f[e]:-f[e])>=1)continue;from[w]=e;q[t++]=w;if(col[w]==0){end=w;break;}}}
      if(end<0)return total;
      for(int v=end;from[v]>=0;){int e=from[v];if(ed[e].second==v){f[e]++;v=ed[e].first;}else{f[e]--;v=ed[e].second;}}
      total++;}
  }};
int main(){int n,k;std::string a,b;while(std::cin>>n>>k>>a>>b){G T(a,n),S(b,n);const int P=4;long E[P]={0},N[P]={0},Ng[P]={0};std::vector<std::thread>th;
    for(int p=0;p<P;p++)th.emplace_back([&,p]{long e=0,c=0,g=0;for(unsigned long x=p;x<(1ul<<n);x+=P)if(T.flow(x)==k){c++;int d=S.flow(x)-k;e+=d;if(d<0)g-=d;}E[p]=e;N[p]=c;Ng[p]=g;});
    for(auto&t:th)t.join();long e=0,c=0,g=0;for(int p=0;p<P;p++)e+=E[p],c+=N[p],g+=Ng[p];
    printf("n=%d k=%d Nk=%ld E=%ld sum|W|=%ld r=%.6f\n",n,k,c,e,e+2*g,(double)e/(e+2*g));fflush(stdout);}
}
