// Independent exact check for sieben-bloecke/ (reviewer's program, shares no code with finite.cpp).
//
//   exact PAIRS m k1 k2 off     n = 3k + off, all block sizes d_1 + ... + d_m = n
//
// Method: Delta(z) = sum over subsets M of the blocks of D_M(z) prod_{M} X_{d_i} prod_{not M} Y_{d_i}.  A block with message * is a
// free leaf.  Tree costs are minimum cuts from a two-colour cost table (Sankoff), not Fitch sets.  [z^i]X_d = 2^i binom(d-1-i, i).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int m, k, n;
ll X[80][40], Y[80][40];

ll binom(int a, int b) {
    if (b < 0 || a < b || a < 0) return 0;
    ll r = 1;
    for (int i = 1; i <= b; i++) r = r * (a - b + i) / i;
    return r;
}
// colour[v] = 0 or 1, or -1 for a free leaf
int cost(const vector<int>& post, const int* colour) {
    vector<array<int, 2>> st;
    for (int v : post)
        if (v >= 0) st.push_back({colour[v] == 1 ? 99 : 0, colour[v] == 0 ? 99 : 0});
        else {
            auto b = st.back(); st.pop_back();
            auto a = st.back(); st.pop_back();
            st.push_back({min(a[0], a[1] + 1) + min(b[0], b[1] + 1), min(a[1], a[0] + 1) + min(b[1], b[0] + 1)});
        }
    return min(st[0][0], st[0][1]);
}
struct Best { ll least = LLONG_MAX, cases = 0, bad = 0; int at[16]; };

// v[M][j]: M subset of the blocks i..m-1 (block i = lowest bit)
void go(const ll* v, int i, int rest, int* size, Best& B) {
    int K = k + 1, left = m - i;
    if (left == 1) {
        ll s = 0;
        for (int j = 0; j <= k; j++) s += Y[rest][j] * v[k - j] + X[rest][j] * v[K + k - j];
        size[i] = rest;
        B.cases++;
        B.bad += s <= 0;
        if (s < B.least) { B.least = s; copy(size, size + m, B.at); }
        return;
    }
    int half = 1 << (left - 1);
    vector<ll> w(half * K);
    for (int d = 1; d <= rest - (left - 1); d++) {
        for (int M = 0; M < half; M++) {
            const ll *a = v + 2 * M * K, *b = a + K;
            for (int e = 0; e <= k; e++) {
                ll s = 0;
                for (int j = 0; j <= e; j++) s += Y[d][j] * a[e - j] + X[d][j] * b[e - j];
                w[M * K + e] = s;
            }
        }
        size[i] = d;
        go(w.data(), i + 1, rest - d, size, B);
    }
}

int main(int argc, char** argv) {
    ifstream f(argv[1]);
    m = atoi(argv[2]);
    int k1 = atoi(argv[3]), k2 = atoi(argv[4]), off = atoi(argv[5]);
    vector<array<vector<int>, 2>> P;
    string line, w;
    while (getline(f, line)) {
        array<vector<int>, 2> p;
        int side = 0;
        stringstream s(line);
        while (s >> w) if (w == "|") side = 1; else p[side].push_back(stoi(w));
        P.push_back(p);
    }
    for (k = k1; k <= k2; k++) {
        n = 3 * k + off;
        if (n < m) continue;
        memset(X, 0, sizeof X); memset(Y, 0, sizeof Y);
        for (int d = 1; d <= n; d++)
            for (int i = 0; i <= k; i++) {
                X[d][i] = binom(d - 1 - i, i) << i;
                if (d >= 2 && i >= 1) Y[d][i] = binom(d - 2 - (i - 1), i - 1) << i;
            }
        Best all;
        int bp = -1;
#pragma omp parallel for schedule(dynamic, 1)
        for (size_t p = 0; p < P.size(); p++) {
            vector<ll> v((1 << m) * (k + 1), 0);
            for (int M = 0; M < 1 << m; M++)
                for (int c = 0; c < 1 << m; c++) {
                    if (c & ~M) continue;
                    int col[16];
                    for (int i = 0; i < m; i++) col[i] = M >> i & 1 ? c >> i & 1 : -1;
                    int t = cost(P[p][0], col), s = cost(P[p][1], col);
                    if (t <= k) v[M * (k + 1) + t] += s - t;
                }
            Best B;
            int size[16];
            go(v.data(), 0, n, size, B);
#pragma omp critical
            {
                all.cases += B.cases; all.bad += B.bad;
                if (B.least < all.least) { ll c = all.cases, b = all.bad; all = B; all.cases = c; all.bad = b; bp = p; }
            }
        }
        printf("m=%d k=%d n=%d: %lld cases, %lld not positive, minimum %lld, pair %d sizes", m, k, n, all.cases, all.bad, all.least, bp);
        for (int i = 0; i < m; i++) printf(" %d", all.at[i]);
        puts(""); fflush(stdout);
    }
}
