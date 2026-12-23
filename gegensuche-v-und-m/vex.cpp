// vex n seconds seed steps mode [T S]: search for small M' = (3R'(1) - (n-8)R(1)) / R(1), computed without sampling.
// T and S are cut at all common clusters; each piece is summed over the messages of its blocks (pairs with large pieces are skipped).
// State: message pair -> sums of 1, t, t^2, W, tW, t^2 W with W = s - t (probabilities, double).  mode 0 random start, 1 many places ((2,2),2)
#include "dbl.h"
#include <map>
#include <functional>
struct Mo { double n0 = 0, n1 = 0, n2 = 0, e0 = 0, e1 = 0, e2 = 0; };
static inline Mo mul(const Mo &a, const Mo &b) { Mo r; r.n0 = a.n0 * b.n0; r.n1 = a.n1 * b.n0 + a.n0 * b.n1; r.n2 = a.n2 * b.n0 + 2 * a.n1 * b.n1 + a.n0 * b.n2; r.e0 = a.e0 * b.n0 + a.n0 * b.e0; r.e1 = a.e1 * b.n0 + a.e0 * b.n1 + a.n1 * b.e0 + a.n0 * b.e1; r.e2 = a.e2 * b.n0 + 2 * a.e1 * b.n1 + a.e0 * b.n2 + a.n2 * b.e0 + 2 * a.n1 * b.e1 + a.n0 * b.e2; return r; }
static inline Mo shift(const Mo &a, int ct, int cs) { double c = ct, d = cs - ct; Mo r; r.n0 = a.n0; r.n1 = a.n1 + c * a.n0; r.n2 = a.n2 + 2 * c * a.n1 + c * c * a.n0; r.e0 = a.e0 + d * r.n0; r.e1 = a.e1 + c * a.e0 + d * r.n1; r.e2 = a.e2 + 2 * c * a.e1 + c * c * a.e0 + d * r.n2; return r; }
static inline void add(Mo &a, const Mo &b) { a.n0 += b.n0; a.n1 += b.n1; a.n2 += b.n2; a.e0 += b.e0; a.e1 += b.e1; a.e2 += b.e2; }
struct Ro { int c, o[MAXM][3]; uint64_t cl[2 * MAXM]; void set(const Tree &t) { c = t.post(t.m - 1, o); for (int l = 0; l < t.m; l++) cl[l] = 1ull << l; for (int i = 0; i < c; i++) cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; } };
typedef array<Mo, 16> St; // index 4a+b
static int missingCount;
double exact(const Tree &T, const Tree &S, double limit = 30000) {
    int n = T.m; static Ro A, B; A.set(T); B.set(S); map<uint64_t, int> inS; for (int i = 0; i < B.c; i++) inS[B.cl[B.o[i][0]]] = B.o[i][0]; for (int l = 0; l < n; l++) inS[1ull << l] = l;
    static St st[2 * MAXM]; static bool same[2 * MAXM]; for (int l = 0; l < n; l++) { st[l] = St(); st[l][5].n0 = st[l][10].n0 = .5; same[l] = true; } missingCount = 0;
    for (int i = 0; i < A.c; i++) { int v = A.o[i][0]; auto it = inS.find(A.cl[v]); if (it == inS.end()) { missingCount++; continue; }
        int kid[MAXM], k = 0; int opsT[MAXM][3], a = 0, opsS[MAXM][3], b = 0, idT[2 * MAXM], idS[2 * MAXM];
        { int s1[2 * MAXM], sp = 0; s1[sp++] = i; while (sp) { int q = s1[--sp]; opsT[a][0] = A.o[q][0]; opsT[a][1] = A.o[q][1]; opsT[a++][2] = A.o[q][2]; for (int h = 1; h < 3; h++) { int x = A.o[q][h]; auto f = inS.find(A.cl[x]); if (f != inS.end()) { kid[k] = x; idT[x] = k; idS[f->second] = k; k++; } else { for (int z = 0; z < A.c; z++) if (A.o[z][0] == x) s1[sp++] = z; } } } }
        if (k > 12) return 99; double combos = 1; bool sm = k == 2; for (int q = 0; q < k; q++) { combos *= same[kid[q]] ? 3 : 9; sm &= same[kid[q]]; } if (combos > limit) return 99; same[v] = sm;
        { int s1[2 * MAXM], sp = 0; for (int z = 0; z < B.c; z++) if (B.o[z][0] == it->second) s1[sp++] = z; while (sp) { int q = s1[--sp]; opsS[b][0] = B.o[q][0]; opsS[b][1] = B.o[q][1]; opsS[b++][2] = B.o[q][2]; for (int h = 1; h < 3; h++) { int x = B.o[q][h]; bool isKid = false; for (int y = 0; y < k; y++) if (A.cl[kid[y]] == B.cl[x]) isKid = true; if (!isKid) for (int z = 0; z < B.c; z++) if (B.o[z][0] == x) s1[sp++] = z; } } }
        // slot numbers: kids 0..k-1, inner nodes k..
        int slT[MAXM][3], slS[MAXM][3]; { int mp[2 * MAXM]; memset(mp, -1, sizeof mp); for (int q = 0; q < k; q++) mp[kid[q]] = q; for (int q = a - 1; q >= 0; q--) { mp[opsT[q][0]] = k + a - 1 - q; } for (int q = a - 1; q >= 0; q--) for (int h = 0; h < 3; h++) slT[a - 1 - q][h] = mp[opsT[q][h]]; memset(mp, -1, sizeof mp); for (int q = 0; q < k; q++) mp[inS[A.cl[kid[q]]]] = q; for (int q = b - 1; q >= 0; q--) mp[opsS[q][0]] = k + b - 1 - q; for (int q = b - 1; q >= 0; q--) for (int h = 0; h < 3; h++) slS[b - 1 - q][h] = mp[opsS[q][h]]; }
        (void)idT; (void)idS; St out = St(); int mt[2 * MAXM], ms[2 * MAXM];
        function<void(int, const Mo &)> rec = [&](int q, const Mo &p) { if (q == k) { int ct = 0, cs = 0; for (int h = 0; h < a; h++) { int z = mt[slT[h][1]] & mt[slT[h][2]]; if (!z) { z = 3; ct++; } mt[slT[h][0]] = z; } for (int h = 0; h < b; h++) { int z = ms[slS[h][1]] & ms[slS[h][2]]; if (!z) { z = 3; cs++; } ms[slS[h][0]] = z; } add(out[4 * mt[k + a - 1] + ms[k + b - 1]], shift(p, ct, cs)); return; }
            for (int s = 5; s < 16; s++) { const Mo &x = st[kid[q]][s]; if (x.n0 == 0) continue; mt[q] = s >> 2; ms[q] = s & 3; rec(q + 1, q ? mul(p, x) : x); } };
        rec(0, Mo()); st[v] = out; }
    int top = T.nb[n - 1][0]; Mo tot; for (int s = 5; s < 16; s++) { const Mo &x = st[top][s]; if (x.n0) for (int c = 1; c < 3; c++) { Mo y = shift(x, !((s >> 2) & c), !((s & 3) & c)); add(tot, y); } }
    if (!missingCount) return 99; // sum tW = -2R, sum t(t-1)W = -4R' - 4R
    double R = -tot.e1 / 2, R1 = -(tot.e2 - tot.e1) / 4 - R; return 3 * R1 / R - (n - 8);
}
int main(int c_, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]), mode = atoi(v[5]), w1[MAXM]; for (int &x : w1) x = 1; if (c_ > 7) { printf("%.6f\n", exact(parse(v[6], n), parse(v[7], n), 1e9)); return 0; }
    uniform_real_distribution<double> U(0, 1); auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }; double glob = 99; string line; long ev = 0, runs = 0, skip = 0;
    while (el() < secs) { runs++; Tree T, S;
        if (mode) { int k = max(1, n / 6 - (int)(r() % 3)), m = n - 5 * k; if (m < 3) { k--; m += 5; } if (m < k) { runs--; continue; } Tree c = random_tree(m, r); string s = show(c, nullptr), a, b; int next = m; size_t i = 0; while (i < s.size()) { if (isdigit(s[i])) { int x = 0; while (i < s.size() && isdigit(s[i])) x = 10 * x + s[i++] - '0'; if (x < k) { auto f = [](int p, int q) { return "(" + to_string(p) + "," + to_string(q) + ")"; }; string p = f(x, next), q = f(next + 1, next + 2), z = f(next + 3, next + 4); next += 5; a += "((" + p + "," + q + ")," + z + ")"; b += "((" + p + "," + z + ")," + q + ")"; } else { a += to_string(x); b += to_string(x); } } else { a += s[i]; b += s[i]; i++; } } T = parse(a, n); S = parse(b, n); }
        else { T = random_tree(n, r); S = T; for (int i = 1 + r() % 5; i; i--) spr(S, r, true); }
        double cur = exact(T, S); for (int it = 0; it < steps && el() < secs; it++) { double temp = .1 * pow(.005, (double)it / steps); Tree S2 = S, T2 = T; int w = r() % 4;
            if (w == 0) spr(T2, r, U(r) < .7); else if (w == 1) spr(S2, r, U(r) < .7); else if (w == 2) { int x = r() % n, y = r() % n; swap_leaves(T2, x, y); swap_leaves(S2, x, y); } else { uint64_t sd = r(); Rng q1(sd), q2(sd); if (U(r) < .5) { spr(T2, q1, true); spr(S2, q2, true); } else { int x = r() % n, y = r() % n; swap_leaves(S2, x, y); } }
            double x = exact(T2, S2); ev++; if (x > 90) { skip++; continue; } if (x <= cur || U(r) < exp((cur - x) / temp)) { cur = x; T = T2; S = S2; if (x < glob - 1e-9) { glob = x; exact(T, S); char b[100]; sprintf(b, "%.6f missing %d ", x, missingCount); line = string(b) + "T=" + show(T, w1) + " S=" + show(S, w1); } } } }
    printf("n=%d mode %d smallest M' %s (runs %ld evals %ld skipped %ld)\n", n, mode, line.c_str(), runs, ev, skip);
}
