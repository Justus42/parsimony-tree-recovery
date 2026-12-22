// Exact lead of T at finite n for pairs with MANY small rearrangements, and simulated annealing over such pairs.
// A pair (T, S) is an expression over leaves with the operations of large_pairs.cpp:
//   J a b = common join,  N a b c: T = ((a,b),c), S = ((a,c),b),  R t s a b c d: rooted shapes t, s on four slots.
// For each pair of root messages the polynomials sum z^t and sum (s-t) z^t are kept up to z^k (dynamic programme,
// all 2^n characters, floating point, all terms summed exactly once). E_k = excess of S on A_k(T), h_k = E_0+..+E_k.
// Reported: r = n E_k / h_{k-1}  (T wins <=> r > 0) and E_k / e_min(k), e_min = 2^(k-1) Cat(k-1).
//
// boundary eval [K]            stdin: lines of large_pairs ("... pair=0=L;1=J,0,0;...;C,x,y"); k = (n-3)/3 or K
// boundary anneal N K SECONDS SEED   minimises r
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <functional>
#include <iostream>
#include <memory>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<double> Poly;
struct Shape { int l[3], r[3]; };
static vector<Shape> shapes;
static int K;
struct Table { Poly p[9], q[9]; };                    // empty = zero
struct Node; typedef shared_ptr<const Node> P;
struct Node { char op; int t = 0, s = 0; vector<P> a; int n = 1, moves = 0; Table f; };

static inline int msg(int x, int y, int& c) { if (x == 2) return y; if (y == 2) return x; if (x == y) return x; c++; return 2; }
static void addmul(Poly& o, const Poly& x, const Poly& y, double w = 1) {
    if (x.empty() || y.empty()) return;
    size_t z = min<size_t>(K + 1, x.size() + y.size() - 1); if (o.size() < z) o.resize(z, 0);
    for (size_t i = 0; i < x.size(); i++) { double c = w * x[i]; if (c == 0) continue; size_t e = min(y.size(), z > i ? z - i : 0); double* d = &o[0] + i; const double* yy = &y[0]; for (size_t j = 0; j < e; j++) d[j] += c * yy[j]; }
}
static void addshift(Poly& o, const Poly& x, int c, double w = 1) { if (x.empty()) return; size_t z = min<size_t>(K + 1, x.size() + c); if (o.size() < z) o.resize(z, 0); for (size_t i = 0; i + c < z; i++) o[i + c] += w * x[i]; }

static P make(char op, vector<P> a, int t = 0, int s = 0) {
    static const Shape j2{{0}, {1}}, nt{{0, 4}, {1, 2}}, ns{{0, 4}, {2, 1}};
    auto o = make_shared<Node>(); o->op = op; o->a = a; o->t = t; o->s = s;
    if (op == 'L') { o->f.p[0] = o->f.p[4] = Poly{0.5}; return o; }
    int m = a.size(); const Shape *T = op == 'J' ? &j2 : op == 'N' ? &nt : &shapes[t], *S = op == 'J' ? &j2 : op == 'N' ? &ns : &shapes[s];
    o->n = 0; for (auto& x : a) o->n += x->n, o->moves += x->moves;
    o->moves += op == 'N' || (op == 'R' && t != s);
    int st[4];
    function<void(int, const Poly&, const Poly&)> go = [&](int i, const Poly& p, const Poly& q) {
        if (i == m) {
            int mt[7], ms[7], ct = 0, cs = 0;
            for (int j = 0; j < m; j++) mt[j] = st[j] / 3, ms[j] = st[j] % 3;
            for (int j = 0; j < m - 1; j++) mt[4 + j] = msg(mt[T->l[j]], mt[T->r[j]], ct), ms[4 + j] = msg(ms[S->l[j]], ms[S->r[j]], cs);
            int z = mt[m + 2] * 3 + ms[m + 2];
            addshift(o->f.p[z], p, ct); addshift(o->f.q[z], q, ct); if (cs != ct) addshift(o->f.q[z], p, ct, cs - ct);
            return;
        }
        for (int v = 0; v < 9; v++) { const Table& x = a[i]->f; if (x.p[v].empty()) continue; Poly b, c; addmul(b, p, x.p[v]); addmul(c, p, x.q[v]); addmul(c, q, x.p[v]); st[i] = v; go(i + 1, b, c); }
    };
    go(0, Poly{1}, Poly{});
    return o;
}
struct Lead { double r, rel, E; };
static Lead lead(const P& x, int n) {                 // x = complete pair (root = any edge point)
    Poly q(K + 1, 0); for (int v = 0; v < 9; v++) for (size_t i = 0; i < x->f.q[v].size(); i++) q[i] += x->f.q[v][i];
    double h = 0; for (int i = 0; i < K; i++) h += q[i];
    if (fabs(h) + fabs(q[K]) < 1e-15) return {1e9, 1e9, 0};
    double lg = lgamma(2 * K - 1) - 2 * lgamma(K) - log(K) + (K - 1 - n) * log(2.0);   // log(e_min / 2^n)
    return {h > 0 ? n * q[K] / h : 1e9, q[K] / exp(lg), q[K]};
}
static string text(const P& x, bool T, int& next) {
    if (x->op == 'L') return to_string(next++);
    vector<string> s; for (auto& a : x->a) s.push_back(text(a, T, next));
    auto j = [](const string& a, const string& b) { return "(" + a + "," + b + ")"; };
    if (x->op == 'J') return j(s[0], s[1]);
    if (x->op == 'N') return T ? j(j(s[0], s[1]), s[2]) : j(j(s[0], s[2]), s[1]);
    const Shape& h = shapes[T ? x->t : x->s]; vector<string> z(7); for (int i = 0; i < 4; i++) z[i] = s[i];
    for (int i = 0; i < 3; i++) z[4 + i] = j(z[h.l[i]], z[h.r[i]]);
    return z[6];
}
static string text(const P& x, bool T) { int n = 0; return text(x, T, n); }

int main(int argc, char** argv) {
    { set<vector<int>> seen; function<void(vector<int>, vector<int>, int)> go = [&](vector<int> act, vector<int> code, int next) {
          if (act.size() == 1) { if (seen.insert(code).second) { Shape s; for (int i = 0; i < 3; i++) s.l[i] = code[2 * i], s.r[i] = code[2 * i + 1]; shapes.push_back(s); } return; }
          for (size_t i = 0; i < act.size(); i++) for (size_t j = i + 1; j < act.size(); j++) { vector<int> b; for (size_t h = 0; h < act.size(); h++) if (h != i && h != j) b.push_back(act[h]); b.push_back(next); auto c = code; c.push_back(act[i]); c.push_back(act[j]); go(b, c, next + 1); } };
      go({0, 1, 2, 3}, {}, 4); }
    if (string(argv[1]) == "eval") {
        string line; while (getline(cin, line)) {
            size_t at = line.find("pair="); if (at == string::npos) continue;
            stringstream ss(line.substr(at + 5)); string it; vector<vector<int>> def; vector<char> op;
            while (getline(ss, it, ';')) { size_t e = it.find('='); string b = e == string::npos ? it : it.substr(e + 1); op.push_back(b[0]); vector<int> v; stringstream s2(b.substr(1)); string x; while (getline(s2, x, ',')) if (!x.empty()) v.push_back(stoi(x)); def.push_back(v); }
            vector<int> size(def.size(), 1); int n = 0; for (size_t i = 0; i < def.size(); i++) if (op[i] != 'L') { size[i] = 0; for (size_t j = op[i] == 'R' ? 2 : 0; j < def[i].size(); j++) size[i] += size[def[i][j]]; n = size[i]; }
            K = argc > 2 ? atoi(argv[2]) : (n - 3) / 3; vector<P> v;
            for (size_t i = 0; i < def.size(); i++) { vector<P> a; int sh = op[i] == 'R' ? 2 : 0; for (size_t j = sh; j < def[i].size(); j++) a.push_back(v[def[i][j]]); v.push_back(make(op[i] == 'C' ? 'J' : op[i], a, sh ? def[i][0] : 0, sh ? def[i][1] : 0)); }
            Lead l = lead(v.back(), n); printf("n=%d k=%d (n-3k=%d) moves=%d r=%.6f E/e_min=%.4f %s\n", n, K, n - 3 * K, v.back()->moves, l.r, l.rel, line.substr(0, at).c_str()); fflush(stdout);
        }
        return 0;
    }
    int n = atoi(argv[2]); K = atoi(argv[3]); double seconds = atof(argv[4]); mt19937_64 rng(atoll(argv[5]));
    auto rnd = [&](int z) { return (int)(rng() % z); }; auto unif = [&]() { return (rng() >> 11) * 0x1p-53; };
    P leaf = make('L', {});
    auto wrap = [&](const P& x, vector<P> a) { return make(x->op, a, x->t, x->s); };
    function<void(const P&, vector<P>&)> collect = [&](const P& x, vector<P>& v) { v.push_back(x); for (auto& a : x->a) collect(a, v); };
    // replace the i-th node in preorder by f(node); f may return null = delete it
    function<P(const P&, int&, const function<P(const P&)>&)> edit = [&](const P& x, int& i, const function<P(const P&)>& f) -> P {
        if (i-- == 0) return f(x);
        vector<P> a = x->a; bool same = true, gone = false;
        for (auto& c : a) if (i >= 0) { P d = edit(c, i, f); same &= d == c; if (!d) gone = true; c = d; }
        if (same) return x;
        if (!gone) return wrap(x, a);
        a.erase(find(a.begin(), a.end(), nullptr)); return a.size() == 1 ? a[0] : a.size() == 2 ? make('J', a) : make('N', a);
    };
    auto count = [](const P& x) { int c = 0; function<void(const P&)> g = [&](const P& y) { c++; for (auto& a : y->a) g(a); }; g(x); return c; };
    auto fix = [&](P x) {                              // restore n leaves
        while (x->n > n) { int i; vector<P> v; collect(x, v); vector<int> ok; for (size_t j = 1; j < v.size(); j++) if (v[j]->n <= x->n - n) ok.push_back(j); i = ok[rnd(ok.size())]; x = edit(x, i, [](const P&) { return P(); }); }
        while (x->n < n) { int i = rnd(count(x)); x = edit(x, i, [&](const P& y) { return make('J', {y, leaf}); }); }
        return x; };
    function<P(int)> grow = [&](int s) -> P {          // random part with s leaves
        if (s == 1) return leaf;
        if (s >= 6 && rnd(3) == 0) { int b = 1 + rnd(s - 2), c = 1 + rnd(s - b - 1); return make('N', {grow(b), grow(c), grow(s - b - c)}); }
        int b = rnd(3) == 0 ? min(s - 1, 2) : rnd(2) ? s / 2 : 1 + rnd(s - 1); return make('J', {grow(b), grow(s - b)}); };
    auto value = [&](const P& x) { return lead(x, n).r; };
    auto end = chrono::steady_clock::now() + chrono::milliseconds((long long)(1000 * seconds)); auto left = [&]() { return chrono::duration<double>(end - chrono::steady_clock::now()).count(); };
    P top; double best = 1e18, minE = 1e18; long long seen = 0; int runs = 0;
    while (left() > 0) {
        P cur = fix(runs % 4 == 3 && top ? top : grow(n)); double v = value(cur); int idle = 0; double temp = 0.3;
        while (left() > 0 && idle < 1500) {
            vector<P> nodes; collect(cur, nodes); int i = rnd(nodes.size()), z = rnd(10); P x = cur, g = nodes[rnd(nodes.size())];
            if (z < 3) x = edit(cur, i, [&](const P& y) { return y->op == 'J' && y->a[0]->op == 'J' ? make('N', {y->a[0]->a[rnd(2)], y->a[0]->a[rnd(2)], y->a[1]}) : y->op == 'N' ? make('J', {make('J', {y->a[0], y->a[1]}), y->a[2]}) : y; });
            else if (z < 6) x = edit(cur, i, [&](const P&) { return g; });                    // copy a part elsewhere
            else if (z < 7) x = edit(cur, i, [&](const P& y) { return grow(min(y->n, 12)); });
            else if (z < 8) x = edit(cur, i, [&](const P& y) { auto a = y->a; shuffle(a.begin(), a.end(), rng); return a.empty() ? y : wrap(y, a); });
            else if (z < 9) { P h = nodes[rnd(nodes.size())]; int j = i; x = edit(cur, j, [](const P&) { return P(); }); if (!x) continue; int c = rnd(count(x)); P moved = nodes[i]; x = edit(x, c, [&](const P& y) { return make('J', {y, moved}); }); }
            else x = edit(cur, i, [&](const P& y) { if (y->op == 'R') return make('R', y->a, rnd(15), rnd(15)); if (y->op == 'J' && y->a[0]->op == 'J' && y->a[1]->op == 'J') return make('R', {y->a[0]->a[0], y->a[0]->a[1], y->a[1]->a[0], y->a[1]->a[1]}, rnd(15), rnd(15)); return y; });
            if (!x || x == cur) { idle++; continue; }
            x = fix(x); double w = value(x); seen++;
            if (x->moves) minE = min(minE, lead(x, n).rel);
            if (w < v - 1e-9) idle = 0; else idle++;
            if (w <= v || unif() < exp((v - w) / temp)) cur = x, v = w;
            temp = max(0.002, temp * 0.999);
            if (v < best - 1e-9) best = v, top = cur;
        }
        runs++;
    }
    Lead l = lead(top, n); printf("n=%d k=%d (n-3k=%d) runs=%d pairs=%lld smallest E/e_min seen=%.6f best: moves=%d r=%.6f E/e_min=%.4f T=%s S=%s\n", n, K, n - 3 * K, runs, seen, minE, top->moves, l.r, l.rel, text(top, 1).c_str(), text(top, 0).c_str());
}
