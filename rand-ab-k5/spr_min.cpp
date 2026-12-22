// Complete: smallest excess over ALL pairs (T, S) that differ by one subtree regrafting, for given n, k.
//
// Such a pair is described by the moved subtree B and the parts x_0, x_1..x_d, y along the path from the old to
// the new edge: T = (x_0,B),x_1,..,x_d,y and S = x_0,x_1,..,x_d,(y,B) as caterpillars of parts. The excess
// depends only on the sizes, so all compositions of n are enumerated (depth first, common prefixes shared).
// d = 1 are the NNI neighbours. usage: spr_min n k
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
typedef long long ll;
static int n, k;
static ll blk[64][2][24];                              // block of size s, state {0} (same for {1}) or {0,1}, by changes
struct State { ll c[4][4][4][24], e[4][4][4][24]; };   // [message in T][message in S][state of B][changes on T]: number, sum of s - t
static inline int join(int a, int b, int& cost) { int x = a & b; cost = !x; return x ? x : 3; }

struct Best { ll v[3] = {LLONG_MAX, LLONG_MAX, LLONG_MAX}; string who[3]; ll patterns = 0, nonpos = 0; };

static void step(const State& s, State& r, int size) {
    memset(&r, 0, sizeof r);
    for (int a = 1; a < 4; a++) for (int b = 1; b < 4; b++) for (int q = 1; q < 4; q++) for (int x = 1; x < 4; x++) {
        int ct, cs, A = join(a, x, ct), B = join(b, x, cs); const ll* w = blk[size][x == 3];
        for (int j = 0; j <= k; j++) { ll c = s.c[a][b][q][j], e = s.e[a][b][q][j]; if (!c) continue; e += c * (cs - ct);
            for (int i = 0; i + j + ct <= k && i <= size / 2; i++) { r.c[A][B][q][i + j + ct] += c * w[i]; r.e[A][B][q][i + j + ct] += e * w[i]; } }
    }
}
static ll finish(const State& s, int size) {
    ll sum = 0;
    for (int a = 1; a < 4; a++) for (int b = 1; b < 4; b++) for (int q = 1; q < 4; q++) for (int y = 1; y < 4; y++) {
        int c1, ct = !(a & y), z = join(y, q, c1), cs = c1 + !(b & z); const ll* w = blk[size][y == 3];
        for (int i = 0; i <= size / 2 && i <= k - ct; i++) { int j = k - ct - i; sum += w[i] * (s.e[a][b][q][j] + s.c[a][b][q][j] * (cs - ct)); }
    }
    return sum;
}
static void go(const State& s, int left, vector<int>& z, Best& best) {
    if (z.size() >= 3 && (left > z[1] || left == z[1])) { // last part y = all remaining leaves; reversal symmetry: x_0 <= y
        ll v = finish(s, left); int d = z.size() - 2, c = min(d, 3) - 1; best.patterns++; best.nonpos += v <= 0;
        if (v < best.v[c]) { best.v[c] = v; string t; for (int x : z) t += to_string(x) + ","; best.who[c] = t + to_string(left); }
    }
    State* r = new State;
    for (int x = 1; x + z[1] <= left; x++) { step(s, *r, x); z.push_back(x); go(*r, left - x, z, best); z.pop_back(); }
    delete r;
}
int main(int argc, char** argv) {
    n = atoi(argv[1]); k = atoi(argv[2]); blk[1][0][0] = 1;
    for (int s = 2; s < 64; s++) for (int i = 0; i < 24; i++) { blk[s][0][i] = blk[s - 1][0][i] + blk[s - 1][1][i]; blk[s][1][i] = i ? 2 * blk[s - 1][0][i - 1] : 0; }
    vector<vector<int>> job; for (int b = 1; b < n; b++) for (int x = 1; b + x < n; x++) for (int y = 1; b + x + y < n; y++) job.push_back({b, x, y});
    Best all;
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t q = 0; q < job.size(); q++) {
        auto z = job[q]; State* s = new State; memset(s, 0, sizeof *s); Best best;
        for (int p = 1; p < 4; p++) for (int x = 1; x < 4; x++) { int c, m = join(p, x, c); for (int i = 0; i <= k; i++) for (int j = 0; i + j + c <= k; j++) { ll w = blk[z[0]][p == 3][i] * blk[z[1]][x == 3][j]; s->c[m][x][p][i + j + c] += w; s->e[m][x][p][i + j + c] -= w * c; } }
        State* r = new State; step(*s, *r, z[2]);
        go(*r, n - z[0] - z[1] - z[2], z, best); delete s; delete r;
#pragma omp critical
        { all.patterns += best.patterns; all.nonpos += best.nonpos; for (int c = 0; c < 3; c++) if (best.v[c] < all.v[c]) all.v[c] = best.v[c], all.who[c] = best.who[c]; }
    }
    printf("n=%d k=%d patterns=%lld excess<=0: %lld", n, k, all.patterns, all.nonpos);
    for (int c = 0; c < 3; c++) printf(" | %s: %lld at B;x0,..,y = %s", c == 0 ? "d=1 (NNI)" : c == 1 ? "d=2" : "d>=3", all.v[c], all.who[c].c_str());
    puts(""); 
}
