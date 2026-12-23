// Exact checker for the flow tables of BEWEIS.md (n = 18, 19, 20).  Integers only.
//
// usage: check_flows SHAPES THREADS TABLE         exit code 0 and "TABLE HOLDS FOR ALL SHAPES" iff everything holds
//
// TABLE: text file
//   n k M Q eps
//   g  g_1 ... g_L
//   o  j v up same down      option j: every x on level v sends M, every y on level v+1 / v / v-1 receives at most up / same / down
//   f  side j other value    amount f of option j for the class (v, other) (side 0, T) or (other, v) (side 1, S)
// (1) for every shape and every option such a transport along single flips exists (over characters up to complement);
// (2) for all classes 1 <= t, s <= L:
//     M([t=k](s-k)Q + g(t) - g(s) - eps[t<k<=s]) + sum of M f sent - sum of (cap * largest f among the possible senders) >= 0.
#include "common.hpp"
struct Opt { int v; ll cap[3]; };               // cap[0]: level v+1, cap[1]: v, cap[2]: v-1

static bool transport(int n, const vector<uint8_t>& t, const vector<vector<u32>>& lev, const vector<int>& id, const Opt& o, ll M, bool& fast) {
    u32 H = 1u << (n - 1), all = 2 * H - 1; auto half = [&](u32 y) { return y & H ? all ^ y : y; };
    const auto& X = lev[o.v]; fast = true;
    // receivers: blocks for the levels v+1, v, v-1
    vector<int> off(4, 0); for (int e = 0; e < 3; e++) { int l = o.v + 1 - e; off[e + 1] = off[e] + (o.cap[e] > 0 && l >= 1 && l < (int)lev.size() ? lev[l].size() : 0); }
    int R = off[3]; vector<int> st{0}, to; to.reserve(X.size() * n); st.reserve(X.size() + 1);
    for (u32 x : X) { for (int i = 0; i < n; i++) { u32 y = half(x ^ 1u << i); int e = o.v + 1 - t[y]; if (e < 0 || e > 2) die("step"); if (off[e + 1] > off[e]) to.push_back(off[e] + id[y]); } st.push_back(to.size()); }
    auto capof = [&](int r) { return r < off[1] ? o.cap[0] : r < off[2] ? o.cap[1] : o.cap[2]; };
    // first try: split in proportion to integer weights, rounded up (so at least M is sent); adjust the weights a few times
    vector<double> a(R); for (int r = 0; r < R; r++) a[r] = 1000. * capof(r) / M;
    vector<ll> got(R), w(R);
    for (size_t i = 0; i < X.size(); i++) if (st[i] == st[i + 1]) return false;
    for (int round = 0; round < 12; round++) {
        for (int r = 0; r < R; r++) w[r] = max(1LL, min(1000000LL, (ll)a[r]));
        fill(got.begin(), got.end(), 0);
        for (size_t i = 0; i < X.size(); i++) { ll p = 0; for (int j = st[i]; j < st[i + 1]; j++) p += w[to[j]]; for (int j = st[i]; j < st[i + 1]; j++) got[to[j]] += (M * w[to[j]] + p - 1) / p; }
        bool ok = true; for (int r = 0; r < R && ok; r++) ok = got[r] <= capof(r);
        if (ok) return true;
        for (int r = 0; r < R; r++) if (got[r] > 0) a[r] = max(1., min(1e6, a[r] * pow((double)capof(r) / got[r], got[r] > capof(r) ? 1. : .5)));
    }
    fast = false;                               // second try: a maximum flow
    int s = X.size() + R, z = s + 1; Flow F(s + 2);
    for (size_t i = 0; i < X.size(); i++) { F.arc(s, i, M, 0); for (int j = st[i]; j < st[i + 1]; j++) F.arc(i, X.size() + to[j], M, 0); }
    for (int r = 0; r < R; r++) F.arc(X.size() + r, z, capof(r), 0);
    return F.run(s, z) == (ll)X.size() * M;
}
int main(int argc, char** argv) {
    if (argc != 4) die("usage");
    vector<Tree> tr = read_shapes(argv[1]); int n0 = tr[0].n; int th = atoi(argv[2]);
    ifstream f(argv[3]); if (!f) die("table"); string line; int n, k; ll M, Q, eps;
    getline(f, line); { stringstream s(line); if (!(s >> n >> k >> M >> Q >> eps) || n != n0 || eps <= 0 || Q <= 0 || M <= 0) die("header"); }
    int L = n / 2; vector<ll> g(L + 2, 0); vector<Opt> op; map<array<int, 3>, ll> fl;
    while (getline(f, line)) {
        stringstream s(line); string h; if (!(s >> h)) continue;
        if (h == "g") { for (int i = 1; i <= L; i++) if (!(s >> g[i])) die("g"); }
        else if (h == "o") { int j; Opt o; if (!(s >> j >> o.v >> o.cap[0] >> o.cap[1] >> o.cap[2]) || j != (int)op.size() || o.v < 1 || o.v > L || (o.v == 1 && o.cap[2]) || min({o.cap[0], o.cap[1], o.cap[2]}) < 0) die("o"); op.push_back(o); }
        else if (h == "f") { int a, j, b; ll v; if (!(s >> a >> j >> b >> v) || a < 0 || a > 1 || j < 0 || j >= (int)op.size() || b < 1 || b > L || v < 0) die("f"); fl[{a, j, b}] = v; }
        else die("line " + line);
    }
    auto get = [&](int a, int j, int b) { auto i = fl.find({a, j, b}); return i == fl.end() ? 0LL : i->second; };
    ll least = INT64_MAX;
    for (int t = 1; t <= L; t++) for (int s = 1; s <= L; s++) {
        ll z = M * ((t == k ? (s - k) * Q : 0) + g[t] - g[s] - (t < k && k <= s ? eps : 0));
        for (int side = 0; side < 2; side++) for (int j = 0; j < (int)op.size(); j++) {
            int own = side ? s : t, oth = side ? t : s, e = op[j].v + 1 - own;
            if (own == op[j].v) z += M * get(side, j, oth);
            if (e >= 0 && e <= 2 && op[j].cap[e]) z -= op[j].cap[e] * max({get(side, j, oth - 1), get(side, j, oth), get(side, j, oth + 1)});
        }
        least = min(least, z);
    }
    printf("inequality (2): smallest value %lld\n", least); if (least < 0) { puts("TABLE FAILS"); return 1; }
    atomic<int> nx{0}, bad{0}; atomic<ll> nf{0}; vector<thread> team;
    for (int h = 0; h < th; h++) team.emplace_back([&] { for (int j; (j = nx++) < (int)tr.size();) {
        auto t = changes(tr[j]); vector<vector<u32>> lev(L + 1); vector<int> id(t.size());
        for (u32 x = 1; x < t.size(); x++) { if (t[x] < 1 || t[x] > L) die("range"); id[x] = lev[t[x]].size(); lev[t[x]].push_back(x); }
        for (size_t i = 0; i < op.size(); i++) { bool fast; if (!transport(n, t, lev, id, op[i], M, fast)) { printf("shape %d, option %zu: no transport\n", j, i); fflush(stdout); bad++; } nf += !fast; }
        if ((j + 1) % 1000 == 0) { printf("  %d shapes\n", j + 1); fflush(stdout); }
    } });
    for (auto& t : team) t.join();
    printf("n = %d, k = %d: %zu shapes, %zu options, %lld maximum flows needed, %d failures\n", n, k, tr.size(), op.size(), (ll)nf, (int)bad);
    puts(bad ? "TABLE FAILS" : "TABLE HOLDS FOR ALL SHAPES"); return bad ? 1 : 0;
}
