// Independent check of ordnung-eins/BEWEIS.md (pull request 130). Shares no code with that directory.
// Trees are rooted at leaf 0; an edge is the node below it, a split is the bit mask of the side without leaf 0.
//   check table            Fitch table behind Lemmas 1 and 2
//   check lemmas N         Lemmas 1, 2 on every shape with <= N leaves and every split, with sharpness controls
//   check all N [i m]      every step for every shape of T and every S with N leaves (part i of m)
//   check random SEC SEED  every step for random pairs, 9..60 leaves, four kinds of pairs
//   check climb SEC SEED   searches for small F_1 and for small slack in (4)
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
#define NEED(c) do { if (!(c)) { printf("FAILED line %d: %s\n", __LINE__, #c); dump(T, S); exit(1); } } while (0)

struct Tree {
    int n = 0, top = 0, cnt = 0;           // top: inner node next to leaf 0
    int kid[128][2], par[128];
    int order[64], m = 0; u64 mask[128];
    bool leaf(int v) const { return v < n; }
    void init(int N) { n = N; cnt = N; top = cnt++; kid[top][0] = 1; kid[top][1] = 2; par[1] = par[2] = top; par[top] = 0; }
    void insert(int y, int v) {            // hang leaf y on the edge above v
        int w = cnt++, p = par[v];
        kid[w][0] = v; kid[w][1] = y; par[w] = p; par[v] = par[y] = w;
        if (p == 0) top = w; else kid[p][kid[p][1] == v] = w;
    }
    void undo(int y) {
        int w = par[y], v = kid[w][0] == y ? kid[w][1] : kid[w][0], p = par[w];
        par[v] = p; if (p == 0) top = v; else kid[p][kid[p][1] == w] = v;
        cnt--;
    }
    void finish() {
        m = 0; int st[128], k = 0; st[k++] = top;
        while (k) { int v = st[--k]; if (leaf(v)) { mask[v] = 1ull << v; continue; } order[m++] = v; st[k++] = kid[v][0]; st[k++] = kid[v][1]; }
        reverse(order, order + m);
        for (int i = 0; i < m; i++) mask[order[i]] = mask[kid[order[i]][0]] | mask[kid[order[i]][1]];
    }
    int len(u64 x) const {
        unsigned char f[128]; int c = 0;
        auto get = [&](int v) { return leaf(v) ? 1 + int(x >> v & 1) : int(f[v]); };
        for (int i = 0; i < m; i++) { int v = order[i], a = get(kid[v][0]), b = get(kid[v][1]); if (a & b) f[v] = a & b; else f[v] = a | b, c++; }
        return c + !(f[top] & (1 + int(x & 1)));
    }
};
void show(const Tree& T, int v) { if (T.leaf(v)) printf("%d", v); else { printf("("); show(T, T.kid[v][0]); printf(","); show(T, T.kid[v][1]); printf(")"); } }
void dump(const Tree& T, const Tree& S) { printf("T=(0,"); show(T, T.top); printf(") S=(0,"); show(S, S.top); printf(")\n"); fflush(stdout); }

string canon(const Tree& T) {              // smallest nested form over all leaf roots
    vector<vector<int>> adj(T.cnt);
    auto link = [&](int a, int b) { adj[a].push_back(b); adj[b].push_back(a); };
    link(0, T.top);
    for (int v = T.n; v < T.cnt; v++) for (int k : {0, 1}) link(v, T.kid[v][k]);
    struct R { vector<vector<int>>& a; string go(int v, int p) { vector<string> s; for (int u : a[v]) if (u != p) s.push_back(go(u, v));
        sort(s.begin(), s.end()); return s.empty() ? "x" : "(" + s[0] + s[1] + ")"; } } r{adj};
    string best; for (int l = 0; l < T.n; l++) { string s = r.go(adj[l][0], l); if (best.empty() || s < best) best = s; }
    return best;
}
vector<int> edgesof(const Tree& T, int leaves) { vector<int> e; for (int v = 1; v < leaves; v++) e.push_back(v); for (int v = T.n; v < T.cnt; v++) e.push_back(v); return e; }
vector<Tree> shapes(int n) {               // grown leaf by leaf, one per isomorphism class
    // inner node numbers start at n, so grow with final n and compare via a copy with fewer leaves
    vector<vector<int>> seqs = {{}};
    for (int k = 4; k <= n; k++) {
        map<string, vector<int>> seen;
        for (auto& q : seqs) for (int c = 0; c < 2 * k - 5; c++) {
            Tree T; T.init(k); auto p = q; p.push_back(c);
            for (int y = 3; y < k; y++) T.insert(y, edgesof(T, y)[p[y - 3]]);
            seen.emplace(canon(T), p);
        }
        seqs.clear(); for (auto& s : seen) seqs.push_back(s.second);
    }
    vector<Tree> out;
    for (auto& q : seqs) { Tree T; T.init(n); for (int y = 3; y < n; y++) T.insert(y, edgesof(T, y)[q[y - 3]]); T.finish(); out.push_back(T); }
    return out;
}

// Everything about T that does not depend on S.
struct Info {
    int n, E; u64 full; vector<u64> e; vector<char> isleaf; vector<int> leafno;
    vector<array<vector<int>, 2>> at;      // at[i][0]: other edges at the lower end, [1]: at the upper end
    vector<u64> two; map<u64, int> id;
    vector<vector<int>> t2;                // t2[i][y]: index in `two` of e_i + y, or -1
    vector<array<vector<int>, 2>> side;    // leaves at the lower / upper side
};
Info info(const Tree& T) {
    Info I; I.n = T.n; I.full = T.n == 64 ? ~0ull : (1ull << T.n) - 1; vector<int> node, pos(T.cnt, -1);
    for (int v = 1; v < T.cnt; v++) { pos[v] = node.size(); node.push_back(v); I.e.push_back(T.mask[v]); }
    I.E = node.size();
    for (int i = 0; i < I.E; i++) {
        int v = node[i]; I.id[I.e[i]] = i; I.isleaf.push_back(T.leaf(v) || v == T.top); I.leafno.push_back(T.leaf(v) ? v : v == T.top ? 0 : -1);
        array<vector<int>, 2> a, s;
        if (!T.leaf(v)) a[0] = {pos[T.kid[v][0]], pos[T.kid[v][1]]};
        if (v != T.top) { int p = T.par[v]; a[1] = {pos[T.kid[p][0] == v ? T.kid[p][1] : T.kid[p][0]], pos[p]}; }
        for (int y = 0; y < T.n; y++) s[I.e[i] >> y & 1 ? 0 : 1].push_back(y);
        I.at.push_back(a); I.side.push_back(s);
    }
    auto nb = [&](int i, int j) { for (auto& s : I.at[i]) for (int k : s) if (k == j) return true; return false; };
    map<u64, int> reps;
    for (int i = 0; i < I.E; i++) for (int j = 0; j < i; j++) {
        u64 x = I.e[i] ^ I.e[j];
        if (nb(i, j) != (I.id.count(x) > 0)) { puts("(2a) fails"); exit(1); }
        if (!nb(i, j)) { reps[x]++; if (T.len(x) != 2) { puts("(2a) fails"); exit(1); } }
    }
    for (auto& r : reps) { if (r.second > 2) { puts("(2b) fails"); exit(1); } I.two.push_back(r.first); }
    if ((long)I.two.size() != 2l * (I.n - 3) * (I.n - 3)) { puts("count of t=2 fails"); exit(1); }
    for (int i = 0; i < I.E; i++) { vector<int> q; for (int y = 0; y < I.n; y++) {
        u64 x = I.e[i] ^ (y ? 1ull << y : I.full & ~1ull); auto it = lower_bound(I.two.begin(), I.two.end(), x);
        q.push_back(it != I.two.end() && *it == x ? it - I.two.begin() : -1); } I.t2.push_back(q); }
    return I;
}
struct Res { long F1, D1; int r; double slack; bool eq; int tightends, typeB; };

// Works in half units (K is a multiple of 1/2).
Res check(const Tree& T, const Info& I, const Tree& S) {
    int n = I.n; vector<int> lam(I.E), s(I.two.size()); long D1 = 0, D2 = 0; int r = 0;
    for (int i = 0; i < I.E; i++) { lam[i] = S.len(I.e[i]) - 1; D1 += lam[i]; r += lam[i] > 0; NEED(!(lam[i] && I.isleaf[i])); }
    if (!r) return {0, 0, 0, 0, true, 0, 0};
    for (size_t j = 0; j < s.size(); j++) { s[j] = S.len(I.two[j]); D2 += s[j] - 2; }
    long F1 = D2 - (n - 9) * D1;
    int rs = 0; for (int v = 1; v < S.cnt; v++) rs += !I.id.count(S.mask[v]); NEED(rs == r);
    vector<char> own(s.size(), 0);
    for (int i = 0; i < I.E; i++) if (lam[i]) for (int y = 0; y < n; y++) if (I.t2[i][y] >= 0) own[I.t2[i][y]]++;
    long sumY = 0; int neg = 0;
    for (size_t j = 0; j < s.size(); j++) { NEED(own[j] <= 2); if (own[j]) sumY += s[j] - 2; else neg += s[j] == 1; }
    NEED(neg <= r); NEED(F1 >= sumY - r - (n - 9) * D1);                       // (3)
    long sumQ2 = 0; int tight = 0, tB = 0;
    for (int i = 0; i < I.E; i++) if (lam[i]) {
        int l = lam[i] + 1; long Q2 = 18 * lam[i];
        for (int k = 0; k < 2; k++) {
            int M = 0, mn = 9, K2 = 0, js = 0;
            for (int y : I.side[i][k]) {
                int p = 1 - (S.len(I.e[i] ^ (y ? 1ull << y : I.full & ~1ull)) - l); NEED(p >= 0 && p <= 2); M += p; mn = min(mn, p);
                int j = I.t2[i][y]; if (j >= 0 && own[j] == 2) { js++; K2 += max(0, s[j] - 2); }
            }
            NEED(M <= 2 * l); if (!mn) NEED(M <= 2 * l - 1);                    // Lemmas 1, 2
            int nl = 0, a = I.at[i][k][0], b = I.at[i][k][1];
            for (int f : {a, b}) if (I.isleaf[f]) { nl++; K2 -= 2; int g = f == a ? b : a; NEED(I.e[g] == (I.e[i] ^ I.e[f]) || I.e[g] == (I.full & ~1ull & (I.e[i] ^ I.e[f]))); if (lam[g]) K2 += 2 * lam[i]; }
            // table in section 4
            auto cherry = [&](int f) { for (auto& z : I.at[f]) if (z.size() == 2 && I.isleaf[z[0]] && I.isleaf[z[1]]) return true; return false; };
            if (nl == 2) NEED(K2 == -4 && !js);
            else if (nl == 1) { int h = I.isleaf[a] ? b : a; NEED(js <= 1); if (lam[i] >= 2) NEED(K2 <= -2 + 3 * lam[i]); else NEED(K2 <= (lam[h] ? 1 : -1)); }
            else { int roles = (cherry(a) && lam[b]) + (cherry(b) && lam[a]); NEED(js == 2 * roles);
                   if (lam[i] >= 2) NEED(K2 <= 2 * lam[i]); else NEED(K2 <= 2 * roles); }
            if (lam[i] >= 2) NEED(K2 <= 3 * lam[i] - 2); else { NEED(2 * M + K2 <= 8); tight += 2 * M + K2 == 8; tB += 2 * M + K2 == 8 && K2 == 2; }
            Q2 -= 2 * M + K2;
        }
        NEED(Q2 >= 2); if (lam[i] >= 2) NEED(Q2 >= 2 * (2 * lam[i] - 2));       // Lemma 3
        sumQ2 += Q2;
    }
    NEED(2 * F1 >= sumQ2 - 2 * r); NEED(F1 >= 0); if (n >= 9) NEED(F1 > 0);      // (4), Theorem 1
    return {F1, D1, r, (sumQ2 - 2 * r) / 2., false, tight, tB};
}
// F_1 from the definition: all 2^(n-1) splits, both lengths by Fitch
long brute(const Tree& T, const Tree& S) {
    long D[3] = {0, 0, 0}; for (u64 x = 0; x < 1ull << T.n; x += 2) { int t = T.len(x); if (t <= 2) D[t] += S.len(x) - t; }
    long R0 = D[1], R1 = D[1] + D[2]; return D[0] ? -999999 : R1 + (8 - T.n) * R0;
}
typedef mt19937_64 Rng;
Tree rnd(int n, Rng& g, double cat) { Tree T; T.init(n); vector<int> name(n); 
    for (int y = 3; y < n; y++) { auto e = edgesof(T, y); T.insert(y, (g() % 1000 < cat * 1000) ? (int)(y - 1) : e[g() % e.size()]); }
    for (int i = 0; i < n; i++) name[i] = i; shuffle(name.begin() + 1, name.end(), g);
    Tree U = T; for (int v = 1; v < n; v++) { U.par[name[v]] = T.par[v]; }
    for (int v = n; v < T.cnt; v++) for (int k : {0, 1}) if (T.leaf(T.kid[v][k])) U.kid[v][k] = name[T.kid[v][k]];
    U.finish(); return U; }
bool below(const Tree& T, int a, int v) { for (; v; v = T.par[v]) if (v == a) return true; return false; }
Tree move(const Tree& S, Rng& g, bool local) {   // local: exchange a node with its uncle; else prune and regraft
    for (;;) { Tree T = S; int v = 1 + g() % (T.cnt - 1), p = T.par[v]; if (p == 0) continue;
        int sib = T.kid[p][T.kid[p][0] == v], q = T.par[p];
        if (local) { if (q == 0) continue; int unc = T.kid[q][T.kid[q][0] == p];
            T.kid[p][T.kid[p][1] == v] = unc; T.kid[q][T.kid[q][1] == unc] = v; T.par[unc] = p; T.par[v] = q; }
        else { int w = 1 + g() % (T.cnt - 1); if (w == p || w == sib || below(T, v, w)) continue;
            T.par[sib] = q; if (q == 0) T.top = sib; else T.kid[q][T.kid[q][1] == p] = sib;
            int z = T.par[w]; T.par[p] = z; if (z == 0) T.top = p; else T.kid[z][T.kid[z][1] == w] = p;
            T.kid[p][0] = v; T.kid[p][1] = w; T.par[w] = p; }
        T.finish(); return T; } }
Tree blow(const Tree& B, const vector<Tree>& pat, int n) { // replace leaf i >= 1 of B by a cherry-or-larger common block
    // pat[i].n = block size + 1 (its leaf 0 is the stem)
    Tree T; T.n = n; T.cnt = n; int next = 1; vector<int> root(B.cnt);
    for (int i = 1; i < B.n; i++) { const Tree& P = pat[i]; if (P.n == 2) { root[i] = next++; continue; }
        vector<int> mp(P.cnt); for (int v = 1; v < P.n; v++) mp[v] = next++; for (int v = P.n; v < P.cnt; v++) mp[v] = T.cnt++;
        for (int v = P.n; v < P.cnt; v++) for (int k : {0, 1}) { T.kid[mp[v]][k] = mp[P.kid[v][k]]; T.par[mp[P.kid[v][k]]] = mp[v]; }
        root[i] = mp[P.top]; }
    for (int v = B.n; v < B.cnt; v++) root[v] = T.cnt++;
    for (int v = B.n; v < B.cnt; v++) for (int k : {0, 1}) { T.kid[root[v]][k] = root[B.kid[v][k]]; T.par[root[B.kid[v][k]]] = root[v]; }
    T.top = root[B.top]; T.par[T.top] = 0; T.finish(); return T; }
double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

template <class F> void every(Tree& S, int y, F f) { if (y == S.n) { S.finish(); f(S); return; } for (int v : edgesof(S, y)) { S.insert(y, v); every(S, y + 1, f); S.undo(y); } }

int main(int c, char** a) {
    string mode = c > 1 ? a[1] : ""; Tree T, S; T.init(3); T.finish(); S = T;
    if (mode == "table") {
        int phi[4][4]; memset(phi, 0, sizeof phi);  // index: 1={0}, 2={1}, 3={0,1}
        phi[1][1] = 0; phi[1][3] = 1; phi[1][2] = 2; phi[3][1] = -1; int bad = 0;
        auto st = [](int p, int q) { return p & q ? p & q : p | q; };
        for (int p = 1; p < 4; p++) for (int q = 1; q < 4; q++) for (int o = 1; o < 4; o++)
            if (phi[p][st(o, q)] + phi[q][st(o, p)] > phi[st(p, q)][o] + 2 * !(p & q)) bad++;
        printf("table: %d of 27 cases fail\n", bad); return bad;
    }
    if (mode == "lemmas") {
        long cases = 0, eq1 = 0, eq2 = 0;
        for (int n = 4; n <= atoi(a[2]); n++) for (auto& U : shapes(n)) for (u64 x = 2; x < 1ull << n; x += 2) {
            T = S = U; int l = U.len(x), sum[2] = {0, 0}, mn[2] = {9, 9};
            for (int y = 0; y < n; y++) { int p = 1 - (U.len(x ^ 1ull << y) - l), f = x >> y & 1; NEED(p >= 0 && p <= 2); sum[f] += p; mn[f] = min(mn[f], p); }
            for (int f : {0, 1}) { cases++; NEED(sum[f] <= 2 * l); if (!mn[f]) { NEED(sum[f] <= 2 * l - 1); eq2 += sum[f] == 2 * l - 1; } else eq1 += sum[f] == 2 * l; } }
        printf("Lemmas 1, 2: %ld cases hold; equality %ld times in 1, %ld times in 2\n", cases, eq1, eq2); return 0;
    }
    if (mode == "all") {
        int n = atoi(a[2]), i = c > 4 ? atoi(a[3]) : 0, m = c > 4 ? atoi(a[4]) : 1, idx = 0;
        for (auto& U : shapes(n)) { Info I = info(U); long cnt = 0, num = 0, zero = 0, low = 1e9, tight = 0, b = 0; double sl = 1e9; idx++; Tree V; V.init(n);
            every(V, 3, [&](Tree& W) { if (num++ % m != i) return; Res r = check(U, I, W); if (r.eq) return; cnt++; zero += r.F1 == 0; low = min(low, r.F1); sl = min(sl, r.slack); tight += r.tightends; b += r.typeB;
                if (n <= 8 && num % 50 == 0 && brute(U, W) != r.F1) { puts("formula (1) fails"); exit(1); } });
            printf("n=%d shape %d: %ld trees S, min F_1 = %ld (%ld times 0), min sum Q - r = %g, ends with M+K=4: %ld, of type B: %ld\n", n, idx, cnt, low, zero, sl, tight, b); fflush(stdout); }
        return 0;
    }
    double end = now() + atof(a[2]); Rng g(atoi(a[3]));
    if (mode == "random") {
        map<int, array<long, 3>> low; long cnt[4] = {0, 0, 0, 0}, tight = 0, b = 0, br = 0; int ns[] = {9, 10, 11, 12, 13, 15, 18, 22, 30, 40, 60};
        while (now() < end) { int kind = g() % 4, n = ns[g() % 11]; double cat = (g() % 3) * .45;
            if (kind == 0) T = rnd(n, g, cat), S = rnd(n, g, (g() % 3) * .45);
            else if (kind == 1 || kind == 2) { S = T = rnd(n, g, cat); for (int k = 1 + g() % (kind == 1 ? 6 : 3); k--;) S = move(S, g, kind == 1); }
            else { int m = 4 + g() % 9; vector<Tree> pat(m); n = 1; for (int i = 1; i < m; i++) { int d = 1 + g() % 4; n += d; if (d == 1) pat[i].n = 2; else pat[i] = rnd(d + 1, g, 0); }
                if (n < 9) continue; Tree A = rnd(m, g, cat), B = g() % 2 ? rnd(m, g, 0) : move(A, g, true); T = blow(A, pat, n); S = blow(B, pat, n); }
            if (g() % 2) swap(T, S);
            Info I = info(T); Res r = check(T, I, S); if (r.eq) continue;
            if (n <= 13 && br < 3000) { br++; NEED(brute(T, S) == r.F1); }
            cnt[kind]++; tight += r.tightends; b += r.typeB; auto& L = low[n]; if (!L[2]++ || r.F1 < L[0]) L[0] = r.F1; }
        printf("random: %ld independent, %ld by exchanges, %ld by regrafting, %ld with common subtrees; formula (1) by full count %ld times\n  tight ends %ld, of type B %ld; min F_1 by n:", cnt[0], cnt[1], cnt[2], cnt[3], br, tight, b);
        for (auto& L : low) printf(" %d:%ld", L.first, L.second[0]); puts(""); return 0;
    }
    if (mode == "climb") {                 // two targets: F_1 itself, and the slack sum Q - r of (4)
        map<int, array<double, 2>> best; long steps = 0; int ns[] = {9, 10, 11, 12, 14, 16, 20};
        while (now() < end) { int n = ns[g() % 7], goal = g() % 2; T = rnd(n, g, (g() % 3) * .45); S = rnd(n, g, 0); double cur = 1e9;
            for (int it = 0; it < 400 && now() < end; it++) { Tree A = T, B = S; if (g() % 2) A = move(A, g, g() % 2); if (g() % 3) B = move(B, g, g() % 2);
                Info I = info(A); Res r = check(A, I, B); steps++; if (r.eq || (goal && r.r < 3)) continue; double v = goal ? r.slack : r.F1;
                if (v <= cur || g() % 50 == 0) { cur = v; T = A; S = B; }
                if (!best.count(n)) best[n] = {1e9, 1e9}; best[n][goal] = min(best[n][goal], v); } }
        printf("climb: %ld pairs; n: min F_1 / min slack of (4) with r >= 3:", steps); for (auto& x : best) printf(" %d: %g/%g", x.first, x.second[0], x.second[1]); puts(""); return 0;
    }
    puts("see head of file"); return 1;
}
