// Independent check of the flow tables for (15,3), (18,4), (19,4), (20,4) (kleine-k/BEWEIS.md, section 5, Lemma 3).
// usage: flows SHAPES THREADS TABLE [FROM TO]
// (1) the inequality of Lemma 3 for all 1 <= t, s <= L, multiplied by M*Q;
// (2) for every shape and option: every x with t(x) = v sends M to neighbours, every y receives at most up / same / down.
//     Shares are integers in units of M / 2^36, rounded up, so everybody sends at least M; receivers are compared exactly.
//     The weights are floating-point guesses; only the integer shares count.  If the shares do not fit after some rounds of adjustment, an integral maximum flow decides.
#include "trees.hpp"
struct Opt { int v; i64 cap[3]; };      // cap: receiver one level up, same level, one level down
static bool maxflow(const vector<int>& st, const vector<int>& to, int R, const vector<i64>& cap, i64 M) {
    int S = st.size() - 1; vector<i64> f(to.size(), 0), need(S, M), room = cap; vector<vector<pair<int, int>>> in(R); for (int s = 0; s < S; s++) for (int e = st[s]; e < st[s + 1]; e++) in[to[e]].push_back({s, e});
    for (;;) { vector<int> ds(S, -1), dr(R, -1), qu; bool open = false;     // distance to a receiver with room
        for (int r = 0; r < R; r++) if (room[r] > 0) dr[r] = 0, qu.push_back(S + r);
        for (size_t h = 0; h < qu.size(); h++) { int z = qu[h]; if (z >= S) { int r = z - S; for (auto [s, e] : in[r]) if (ds[s] < 0) { ds[s] = dr[r] + 1; qu.push_back(s); if (need[s] > 0) open = true; } }
            else for (int e = st[z]; e < st[z + 1]; e++) if (f[e] > 0 && dr[to[e]] < 0) dr[to[e]] = ds[z] + 1, qu.push_back(S + to[e]); }
        if (!open) break;
        vector<int> cs(st.begin(), st.end() - 1), cr(R, 0);
        auto fs = [&](auto&& self, int s, i64 a) -> i64 { i64 done = 0; for (; cs[s] < st[s + 1]; cs[s]++) { int e = cs[s], r = to[e]; if (dr[r] < 0 || dr[r] != ds[s] - 1) continue;
                i64 g = 0, want = a - done; if (room[r] > 0) { g = std::min(want, room[r]); room[r] -= g; }
                for (; g < want && dr[r] > 0 && cr[r] < (int)in[r].size(); cr[r]++) { auto [s2, e2] = in[r][cr[r]]; if (f[e2] <= 0 || ds[s2] != dr[r] - 1) continue; i64 b = self(self, s2, std::min(want - g, f[e2])); f[e2] -= b; g += b; if (g == want) break; }
                f[e] += g; done += g; if (done == a) return done; } return done; };
        for (int s = 0; s < S; s++) if (need[s] > 0 && ds[s] >= 0) need[s] -= fs(fs, s, need[s]); }
    vector<i64> got(R, 0); for (int s = 0; s < S; s++) { i64 z = 0; for (int e = st[s]; e < st[s + 1]; e++) { if (f[e] < 0) fail("flow"); z += f[e]; got[to[e]] += f[e]; } if (z != M) return false; }
    for (int r = 0; r < R; r++) if (got[r] > cap[r]) fail("cap"); return true;
}
int main(int argc, char** argv) {
    int n; auto sh = load_shapes(argv[1], n); int th = atoi(argv[2]); auto ln = read_list(argv[3]); std::istringstream h(ln[0]); i64 nn, k, M, Q, eps; h >> nn >> k >> M >> Q >> eps;
    if (!h || nn != n || M <= 0 || Q <= 0 || eps <= 0) fail("header"); int L = n / 2; vector<i64> g(L + 1); vector<Opt> op; vector<vector<vector<i64>>> f(2);
    for (size_t i = 1; i < ln.size(); i++) { std::istringstream in(ln[i]); char z; in >> z;
        if (z == 'g') for (int a = 1; a <= L; a++) in >> g[a];
        else if (z == 'o') { size_t j; Opt o; in >> j >> o.v >> o.cap[0] >> o.cap[1] >> o.cap[2]; if (j != op.size() || o.v < 1 || o.v > L || std::min({o.cap[0], o.cap[1], o.cap[2]}) < 0) fail("option"); op.push_back(o); for (auto& a : f) a.push_back(vector<i64>(L + 3, 0)); }
        else if (z == 'f') { int s, j, a; i64 v; in >> s >> j >> a >> v; if (!in || s < 0 || s > 1 || j < 0 || j >= (int)op.size() || a < 1 || a > L || v < 0) fail("f"); f[s][j][a] = v; } else fail("line"); if (!in) fail("line"); }
    i128 least = (i128)1 << 100;
    for (int t = 1; t <= L; t++) for (int s = 1; s <= L; s++) { i128 z = (i128)M * ((t == k ? (s - k) * Q : 0) + g[t] - g[s] - (t < k && k <= s ? eps : 0));
        for (size_t j = 0; j < op.size(); j++) for (int side = 0; side < 2; side++) { int a = side ? s : t, b = side ? t : s; auto& F = f[side][j]; if (a == op[j].v) z += (i128)M * F[b]; int e = op[j].v + 1 - a; if (e >= 0 && e <= 2) z -= (i128)op[j].cap[e] * std::max({F[b - 1], F[b], F[b + 1]}); }
        least = std::min(least, z); if (z < 0) { printf("inequality fails at t = %d, s = %d\nREJECTED\n", t, s); return 1; } }
    printf("inequality holds, least value %.6g\n", (double)least); fflush(stdout);
    int from = argc > 5 ? atoi(argv[4]) : 0, till = argc > 5 ? std::min<int>(atoi(argv[5]), sh.size()) : sh.size(); std::atomic<int> bad{0}, slow{0}; vector<std::atomic<int>> badj(op.size());
    parallel(th, till - from, [&](int i) { const u32 H = 1u << (n - 1), all = 2 * H - 1; auto t = scores(sh[from + i]); vector<vector<u32>> lev(L + 2); vector<int> id(H); for (u32 x = 1; x < H; x++) { if (t[x] < 1 || t[x] > L) fail("level"); id[x] = lev[t[x]].size(); lev[t[x]].push_back(x); }
        for (size_t j = 0; j < op.size(); j++) { auto& o = op[j]; int off[4] = {0}; for (int e = 0; e < 3; e++) { int l = o.v + 1 - e; off[e + 1] = off[e] + (o.cap[e] > 0 && l >= 1 && l <= L ? lev[l].size() : 0); } int R = off[3]; vector<i64> cap(R); for (int e = 0; e < 3; e++) for (int r = off[e]; r < off[e + 1]; r++) cap[r] = o.cap[e];
            vector<int> st{0}, to; to.reserve(lev[o.v].size() * n); for (u32 x : lev[o.v]) { for (int b = 0; b < n; b++) { u32 y = x ^ 1u << b; if (y >= H) y ^= all; if (!y) continue; int e = o.v + 1 - t[y]; if (e < 0 || e > 2) fail("step"); if (off[e + 1] > off[e]) to.push_back(off[e] + id[y]); } st.push_back(to.size()); }
            int S = st.size() - 1; const i64 U = (i64)1 << 36; vector<double> w(R); for (int r = 0; r < R; r++) w[r] = cap[r]; bool ok = false, dead = false; vector<i64> got(R);
            for (int round = 0; round < 40 && !ok && !dead; round++) { std::fill(got.begin(), got.end(), 0); for (int s = 0; s < S; s++) { double z = 0; for (int e = st[s]; e < st[s + 1]; e++) z += w[to[e]]; if (!(z > 0)) { dead = true; break; } i64 sent = 0; for (int e = st[s]; e < st[s + 1]; e++) { i64 a = (i64)(w[to[e]] / z * U) + 1; sent += a; got[to[e]] += a; } if (sent < U) got[0] = INT64_MAX / 2; }
                ok = !dead; for (int r = 0; r < R; r++) if ((i128)got[r] * M > (i128)cap[r] * U) { ok = false; double q = (double)cap[r] * U / ((double)got[r] * M) * 0.999; w[r] *= q * q * q; } }
            if (!ok && !dead) { slow++; ok = maxflow(st, to, R, cap, M); } if (!ok) { bad++; badj[j]++; } } });
    printf("n = %d, k = %d: shapes %d..%d, %zu options, %d maximum flows, %d failures (", n, (int)k, from, till - 1, op.size(), (int)slow, (int)bad); for (auto& b : badj) printf(" %d", (int)b); printf(" )\n%s\n", bad ? "REJECTED" : till - from == (int)sh.size() ? "HOLDS FOR ALL SHAPES" : "HOLDS FOR THIS RANGE"); return bad > 0;
}
