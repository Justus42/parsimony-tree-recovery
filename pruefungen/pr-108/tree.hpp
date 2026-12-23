#pragma once
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned char u8;
// l(x) = smallest number of changed edges, by the two-state minimum DP (cost of subtree if its root is 0 / 1), tree in postfix
inline int len1(const string&p,int x){int a[64],b[64],s=0,lf=0;for(char c:p){if(c=='l'){int v=x>>lf++&1;a[s]=v?99:0;b[s]=v?0:99;s++;}else{s--;
  int a1=min(a[s-1],b[s-1]+1),b1=min(b[s-1],a[s-1]+1),a2=min(a[s],b[s]+1),b2=min(b[s],a[s]+1);a[s-1]=a1+a2;b[s-1]=b1+b2;}}return min(a[0],b[0]);}
inline vector<u8> lens(const string&p,int n){vector<u8> t(1<<n);for(int x=0;x<1<<n;x++)t[x]=len1(p,x);return t;}
