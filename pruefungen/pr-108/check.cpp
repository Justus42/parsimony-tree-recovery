// Exact verification of one certificate on the full colour cube. Trusts nothing in the file except that weights are numbers:
// negative weights are rejected, every weighted inequality is a true square / one-leaf step / monotonicity of the 2^n characters.
// z[x][j]=[s(x)>=j].  usage: check postfix file [S-postfix...]
#include "tree.hpp"
typedef __int128 LL;
int main(int c,char**v){string p=v[1];ifstream f(v[2],ios::binary);ll H[7];f.read((char*)H,56);int n=H[0],k=H[1],K=H[2],m=H[3];ll nf=H[4],ng=H[5],eta=H[6];
 if(count(p.begin(),p.end(),'l')!=n||count(p.begin(),p.end(),'+')!=n-1||K!=n/2||eta<0){puts("bad header");return 1;}
 int N=1<<n;vector<ll>mu(K);vector<int>o(N),q(4*nf),e(2*ng);vector<ll>wq(nf),we(ng*(K-1)),wm((ll)m*(K-1));
 auto rd=[&](auto&a){f.read((char*)a.data(),a.size()*sizeof(a[0]));};rd(mu);rd(o);rd(q);rd(wq);rd(e);rd(we);rd(wm);if(!f||f.peek()!=EOF){puts("bad file");return 1;}
 for(int x:o)if(x<0||x>=m){puts("bad label");return 1;}
 ll mx=0;for(auto*a:{&wq,&we,&wm})for(ll w:*a){if(w<0){puts("negative weight");return 1;}mx=max(mx,w);}for(ll w:mu)mx=max(mx,llabs(w));mx=max(mx,eta);
 if((LL)mx*(4*n*n+8*n+64)>(LL)4e18){puts("overflow risk");return 1;}
 const ll S=1ll<<40;auto t=lens(p,n);vector<ll>cnt(n+2);for(u8 a:t)cnt[a]++;
 unordered_map<ll,ll>Q,E;Q.reserve(2*nf);E.reserve(2*ng);auto key=[&](ll a,ll b,ll c,ll d){if(a>b)swap(a,b);if(c>d)swap(c,d);return ((a*m+b)*m+c)*m+d;};
 for(ll i=0;i<nf;i++)Q[key(q[2*0+4*i],q[4*i+1],q[4*i+2],q[4*i+3])]=wq[i];for(ll i=0;i<ng;i++)E[(ll)e[2*i]*m+e[2*i+1]]=i;
 // residual objective: D + k N_k = sum_{t(x)=k} sum_j z[x][j]
 vector<ll>r((ll)N*(K+1));LL bound=-(LL)k*cnt[k]*S;
 for(int x=0;x<N;x++)for(int j=1;j<=K;j++)r[(ll)x*(K+1)+j]=(t[x]==k?S:0)-mu[j-1]+eta*t[x];
 for(int j=1;j<=K;j++){ll M=0;for(int a=j;a<=n;a++)M+=cnt[a];bound+=(LL)mu[j-1]*M;}     // sum_x z[x][j] = #{t>=j}  (Steel)
 {LL q2=0;for(int a=0;a<=n;a++)q2+=(LL)cnt[a]*a*a;bound+=(LL)eta*(2-q2);}                   // sum t(t-s) >= 2
 for(int i=0;i<n;i++)for(int l=0;l<i;l++){int I=1<<i,L=1<<l;for(int x=0;x<N;x++)if(!(x&(I|L))){auto h=Q.find(key(o[x],o[x|I|L],o[x|I],o[x|L]));if(h==Q.end()||!h->second)continue;ll w=h->second;
   for(int j=1;j<=K;j++){r[(ll)x*(K+1)+j]+=w;r[(ll)(x|I|L)*(K+1)+j]+=w;r[(ll)(x|I)*(K+1)+j]-=w;r[(ll)(x|L)*(K+1)+j]-=w;}}}
 for(int x=0;x<N;x++){for(int i=0;i<n;i++){int y=x^1<<i;auto h=E.find((ll)o[x]*m+o[y]);if(h==E.end())continue;for(int j=1;j<K;j++){ll w=we[h->second*(K-1)+j-1];r[(ll)y*(K+1)+j]-=w;r[(ll)x*(K+1)+j+1]+=w;}} // z[y][j]>=z[x][j+1]
  for(int j=1;j<K;j++){ll w=wm[(ll)o[x]*(K-1)+j-1];r[(ll)x*(K+1)+j]-=w;r[(ll)x*(K+1)+j+1]+=w;}}
 for(int x=1;x<N-1;x++){int pc=__builtin_popcount(x),u=min(pc,n-pc);bound+=r[(ll)x*(K+1)+1];for(int j=2;j<=u;j++)bound+=min<ll>(0,r[(ll)x*(K+1)+j]);}
 printf("exact bound %.6f %s",(double)bound/(double)S,bound>0?"BEATS all S":"no");
 // optional: compare with real trees S (same leaf numbering by a random permutation)
 if(c>3){int seeds=atoi(v[3]);mt19937 g(7);ifstream sf("shapes"+to_string(n)+".txt");vector<string>P;string s;while(sf>>s)P.push_back(s);ll mn=1e18;
  for(int a=0;a<seeds;a++){auto u=lens(P[g()%P.size()],n);vector<int>pi(n);iota(pi.begin(),pi.end(),0);for(int b=0;b<int(1+g()%n);b++)swap(pi[g()%n],pi[g()%n]);ll D=0,d2=0;
   for(int x=0;x<N;x++){int y=0;for(int i=0;i<n;i++)y|=(x>>i&1)<<pi[i];d2+=(ll)(u[y]-t[x])*(u[y]-t[x]);if(t[x]==k)D+=u[y]-k;}
   if(d2)mn=min(mn,D);}
  printf(" | smallest D over %d random real S: %lld",seeds,mn);}
 puts("");}
