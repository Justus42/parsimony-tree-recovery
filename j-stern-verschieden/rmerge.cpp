#include "common.h"
// all merges: T-cherries (X,Y) of blocks not cherry in S; new trees S'
void merges(const Tr&T,const Tr&S,const Dir&dT,const Dir&dS,vector<Tr>&out,vector<int>&which){
  out.clear();which.clear();int n=T.n;unordered_map<U,pair<int,int>>inS;for(auto&e:dS.h)inS[e.second.first]=e.first;unordered_set<U>inT;for(auto&e:dT.h)inT.insert(e.second.first);
  vector<unsigned>mx;for(auto&e:dS.h)if(inT.count(e.second.first))mx.push_back(e.second.second);
  auto inside=[&](unsigned a){for(unsigned m:mx)if((a&m)==a&&a!=m)return true;return false;};
  int c=0;for(int v=n;v<2*n-2;v++)for(int i=0;i<3;i++){int u=T.nb[v][i],a=T.nb[v][(i+1)%3],b=T.nb[v][(i+2)%3];U ha=dT.h.at({v,a}).first,hb=dT.h.at({v,b}).first,hv=dT.h.at({u,v}).first;if(!inS.count(ha)||!inS.count(hb)||inS.count(hv))continue;
    c++;Tr s=S;auto ea=inS[ha],eb=inS[hb];unsigned rem=dS.h.at(ea).second|dS.h.at(eb).second;unsigned full=(1u<<n)-1;detach(s,ea.first,ea.second);
    int pb=-1;for(int j=0;j<3;j++)if(eb.second<n){pb=s.nb[eb.second][0];}
    if(eb.second>=n){ // neighbour of root of Y outside: the original one possibly replaced
      pb=-1;for(int j=0;j<3;j++){int w=S.nb[eb.second][j];if(w==eb.first)pb=s.nb[eb.second][j];}}
    auto[x,y]=detach(s,pb,eb.second);
    vector<pair<int,int>>e;function<unsigned(int,int)>f=[&](int w,int pr)->unsigned{unsigned m=w<n?1u<<w:0;for(int j=0;j<(w<n?1:3);j++)if(s.nb[w][j]!=pr){m|=f(s.nb[w][j],w);}
      if(!inside(m)&&!inside(full&~m&~rem))e.push_back({pr,w});return m;};
    unsigned mm=f(x,y);(void)mm;{function<unsigned(int,int)>g=[&](int w,int pr)->unsigned{unsigned m=w<n?1u<<w:0;for(int j=0;j<(w<n?1:3);j++)if(s.nb[w][j]!=pr)m|=g(s.nb[w][j],w);if(pr!=x&&!inside(m)&&!inside(full&~m&~rem))e.push_back({pr,w});return m;};g(y,x);}
    int p=ea.first,q=pb;
    // cherry node p: ea.second, eb.second, q ; q inserted
    for(auto[g,h]:e){Tr z=s;attach(z,q,p,g,h);z.nb[p][0]=ea.second;z.nb[p][1]=eb.second;z.nb[p][2]=q;
      auto fix=[&](int r,int oldp){if(r<n)z.nb[r][0]=p;else{for(int j=0;j<3;j++)if(z.nb[r][j]==oldp){z.nb[r][j]=p;break;}}};
      fix(ea.second,ea.first);fix(eb.second,pb);out.push_back(z);which.push_back(c-1);}}
}
int main(int ac,char**av){string mode=av[1];
  if(mode=="pairs"){ // stdin: T S per line
    string a,b;while(cin>>a>>b){Tr T=parse(a),S=parse(b);int n=T.n;Eng E;E.init(n);E.setT(T);Dir dT(T),dS(S);vector<Tr>o;vector<int>w;merges(T,S,dT,dS,o,w);ll d0[MN];E.D(S,d0);Range R(n,14,1);int nc=w.empty()?0:w.back()+1;
      printf("n=%d merges=%zu cherries=%d\n",n,o.size(),nc);vector<vector<ll>>ds;for(auto&z:o){ll d[MN];E.D(z,d);ds.emplace_back(d,d+E.K+1);}
      for(size_t i=0;i<R.ka.size();i++){double v0=(double)R.val(i,d0);vector<double>best(nc,1e300);for(size_t j=0;j<o.size();j++)best[w[j]]=min(best[w[j]],(double)R.val(i,ds[j].data()));double m=1e300;for(double x:best)m=min(m,x);
        if(m>=v0||R.ka[i][1]==max(0,(3*R.ka[i][0]+3-n+1)/2)){printf("  k=%d a=%d A=%.0f best ratio per cherry:",R.ka[i][0],R.ka[i][1],v0);for(double x:best)printf(" %.4f",x/v0);puts(m>=v0?"  **FAIL":"");}}}
    return 0;}
  int n=atoi(av[2]),k=atoi(av[3]);double sec=atof(av[4]);mt19937_64 r(atoi(av[5]));int a0=max(0,(3*k+3-n+1)/2);Range R0(n,k,0);int ix=k-1;(void)a0;
  Eng E;E.init(n);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double gb=-1e9;string gT,gS;ll ev=0;
  auto score=[&](const Tr&T,const Tr&S)->double{E.setT(T);Dir dT(T),dS(S);if(str(T)==str(S))return -1e9;vector<Tr>o;vector<int>w;merges(T,S,dT,dS,o,w);if(o.empty())return -1e9;ll d[MN];E.D(S,d);double v0=(double)R0.val(ix,d);if(v0<=0)return -1e9;double m=1e300;for(auto&z:o){E.D(z,d);m=min(m,(double)R0.val(ix,d));}ev++;return m/v0-1;};
  while(el()<sec){Tr T=rnd(n,r),S=T;int m=2+r()%6;for(int i=0;i<m;i++)sprrnd(S,r);double c=score(T,S);double Te=0.05;int stall=0;
    while(el()<sec&&stall<600){Tr T2=T,S2=S;int q=r()%4;if(q==0)sprrnd(S2,r);else if(q==1)sprrnd(T2,r);else if(q==2)swaplv(S2,r()%n,r()%n);else{int a=r()%n,b=r()%n;swaplv(T2,a,b);if(r()%2)sprrnd(S2,r);}
      double c2=score(T2,S2);if(c2>=c||exp((c2-c)/Te)>(r()%1000000)/1e6){if(c2>c)stall=0;T=T2;S=S2;c=c2;}else stall++;stall++;Te=max(0.002,Te*0.995);if(c>gb){gb=c;gT=str(T);gS=str(S);}}}
  printf("n=%d k=%d a=%d evals=%lld max(min A'/A -1)=%.5f\n%s %s\n",n,k,R0.ka[ix][1],ev,gb,gT.c_str(),gS.c_str());
}
