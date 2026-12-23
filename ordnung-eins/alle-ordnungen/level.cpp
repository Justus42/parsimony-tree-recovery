// At the edge n = 3k + 3: lead per character against the loss that Lemma 1 of ordnung-eins/ allows.   usage: level n seed
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
int n; mt19937 rng;
struct Tree { int L[60], R[60], root; };
int fitch(const Tree &t, int v, u x, int &c) {
  if (v < n) return x >> v & 1 ? 2 : 1;
  int a = fitch(t, t.L[v], x, c), b = fitch(t, t.R[v], x, c);
  if (a & b) return a & b;
  c++; return a | b;
}
int len(const Tree &t, u x) { int c = 0, a = fitch(t, t.root, x, c); return c + !(a & (x & 1 ? 2 : 1)); }
Tree grow(bool caterpillar) {
  Tree t; t.root = 1;
  for (int k = 2; k < n; k++) {
    int nn = n + k - 2; vector<int *> slot; 
    function<void(int *)> rec = [&](int *p) { slot.push_back(p); if (*p >= n) { rec(&t.L[*p]); rec(&t.R[*p]); } };
    rec(&t.root);
    int *p = caterpillar ? &t.root : slot[rng() % slot.size()];
    t.L[nn] = *p; t.R[nn] = k; *p = nn;
  }
  return t;
}
Tree nni(Tree t) {
  while (true) { int v = n + rng() % (n - 2); int *a = &t.L[v], *b = &t.R[v]; if (rng() & 1) swap(a, b); if (*a < n) continue; swap(rng() & 1 ? t.L[*a] : t.R[*a], *b); return t; }
}
Tree relabel(Tree t) {
  vector<int> p(n); iota(p.begin(), p.end(), 0); shuffle(p.begin() + 1, p.end(), rng);
  for (int v = n; v < 2 * n - 2; v++) { if (t.L[v] < n) t.L[v] = p[t.L[v]]; if (t.R[v] < n) t.R[v] = p[t.R[v]]; }
  return t;
}
int main(int c, char **v) {
  n = atoi(v[1]); rng.seed(atoi(v[2])); int k = (n - 3) / 3;
  const char *name[] = {"one NNI, random T", "one NNI, caterpillar T", "random T, relabelled", "caterpillar, relabelled"};
  for (int mode = 0; mode < 4; mode++) {
    Tree T = grow(mode & 1), S = mode < 2 ? nni(T) : relabel(T);
    // Lead D_k, summed over splits.  Leaf step, averaged over all leaves y (pen as in ordnung-eins/BEWEIS.md, section 2):
    //   W    = #(T decided, S undecided) - #(T undecided, S decided), over colourings without y with k - 1 changes in T
    //   most = the largest W that Lemma 1 permits.   E = part of D_k not coming from the leads without y.
    double lead = 0, Ak = 0, W = 0, most = 0, E = 0, E2 = 0;
    auto pens = [&](const Tree &t, u x, int l) { vector<int> p(n); for (int i = 0; i < n; i++) p[i] = 1 - (len(t, x ^ 1u << i) - l); return p; };
    for (u y = 0; y < 1u << (n - 1); y++) {
      u x = y << 1; int t = len(T, x); if (t != k && t != k - 1) continue;
      int s = len(S, x); auto p = pens(T, x, t), q = pens(S, x, s);
      int t0 = 0, down = 0, w = 0, up = 0, downT = 0;
      for (int i = 0; i < n; i++) {
        t0 += p[i] == 0; down += q[i] == 2; downT += p[i] == 2;
        w += (p[i] == 0 && q[i] == 1) - (p[i] == 1 && q[i] == 0);
        up += (p[i] == 0 && q[i] == 2) + (p[i] == 1 && q[i] == 0);   // S decided, against T or with T undecided
      }
      if (t == k) { Ak++; lead += s - t; E += down - downT; E2 += up; }
      else { W += w; most += min(t0, 4 * s - 2 * down); E2 -= up + w; }
    }
    assert(abs(E - E2) < 1e-6);
    printf("n = %d, k = %d, %-24s lead %.4f | mean over leaves: W %+.4f, Lemma 1 permits %.4f = %.1f x lead\n", n, k, name[mode], lead / Ak, W / n / Ak, most / n / Ak, most / n / lead);
  }
}
