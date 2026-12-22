// Exact check of [z^k] sum_x z^l(x,T) (l(x,S)-l(x,T)) > 0 for all pairs in a file and all block sizes d_1+...+d_m = n.
// usage: finite m k1 k2 pairs [n]      n = 3k+3 unless given.  All numbers are integers below 2^50.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int m, k;
vector<vector<ll>> X, Y;  // X[d][i]: characters on a block of d leaves with i changes and message a (same for b); Y: message *

int changes(const vector<int>& tree, const int* msg) {
    int st[32], n = 0, c = 0;
    for (int v : tree)
        if (v >= 0) st[n++] = msg[v];
        else {
            int b = st[--n], a = st[--n], j = a & b;
            if (!j) { c++; j = a | b; }
            st[n++] = j;
        }
    return c;
}
struct Result { ll least = LLONG_MAX, cases = 0; int at[16]; };

// t[message pattern of the remaining blocks][number of changes so far]
void rec(const ll* t, int len, int rest, int left, int* size, Result& r) {
    int K = k + 1;
    if (left == 1) {
        ll v = 0;
        for (int i = 0; i < K; i++) v += X[rest][i] * (t[k - i] + t[K + k - i]) + Y[rest][i] * t[2 * K + k - i];
        size[m - 1] = rest;
        r.cases++;
        if (v < r.least) { r.least = v; copy(size, size + m, r.at); }
        return;
    }
    int h = len / 3;
    vector<ll> b(h * K);
    for (int d = 1; d <= rest - left + 1; d++) {
        fill(b.begin(), b.end(), 0);
        for (int j = 0; j < h; j++)
            for (int i = 0; i < K; i++) {
                if (!X[d][i] && !Y[d][i]) continue;
                for (int e = i; e < K; e++)
                    b[j * K + e] += X[d][i] * (t[j * K + e - i] + t[(h + j) * K + e - i]) + Y[d][i] * t[(2 * h + j) * K + e - i];
            }
        size[m - left] = d;
        rec(b.data(), h, rest - d, left - 1, size, r);
    }
}

int main(int argc, char** argv) {
    if (argc < 5) return 2;
    m = atoi(argv[1]);
    int k1 = atoi(argv[2]), k2 = atoi(argv[3]), n3 = lround(pow(3, m));
    ifstream f(argv[4]);
    vector<array<vector<int>, 2>> P;
    string line, w;
    while (getline(f, line)) {
        array<vector<int>, 2> p;
        stringstream s(line);
        int second = 0;
        while (s >> w)
            if (w == "|") second = 1;
            else p[second].push_back(stoi(w));
        P.push_back(p);
    }
    if (P.empty()) return 2;
    bool ok = true;
    for (k = k1; k <= k2; k++) {
        int n = argc > 5 ? atoi(argv[5]) : 3 * k + 3;
        if (n < m) continue;
        X.assign(n + 1, vector<ll>(k + 1, 0));
        Y = X;
        X[1][0] = X[2][0] = 1;
        for (int d = 3; d <= n; d++)
            for (int i = 0; i <= k; i++) X[d][i] = X[d - 1][i] + (i ? 2 * X[d - 2][i - 1] : 0);
        for (int d = 2; d <= n; d++)
            for (int i = 1; i <= k; i++) Y[d][i] = 2 * X[d - 1][i - 1];
        Result best;
        ll cases = 0;
        int bp = -1;
#pragma omp parallel for schedule(dynamic, 1)
        for (size_t p = 0; p < P.size(); p++) {
            vector<ll> t(n3 * (k + 1), 0);
            for (int i = 0; i < n3; i++) {
                int msg[16], j = i;
                for (int e = m - 1; e >= 0; e--) { msg[e] = j % 3 + 1; j /= 3; }
                int a = changes(P[p][0], msg);
                if (a <= k) t[i * (k + 1) + a] = changes(P[p][1], msg) - a;
            }
            Result r;
            int size[16];
            rec(t.data(), n3, n, m, size, r);
#pragma omp critical
            {
                cases += r.cases;
                if (r.least < best.least || (r.least == best.least && int(p) < bp)) { best = r; bp = p; }
            }
        }
        printf("m=%d k=%d n=%d: %lld cases, minimum %lld at pair %d, sizes", m, k, n, cases, best.least, bp);
        for (int i = 0; i < m; i++) printf(" %d", best.at[i]);
        ok &= best.least > 0;
        puts(best.least > 0 ? "  OK" : "  FAILED");
        fflush(stdout);
    }
    return !ok;
}
