// Direct count over all 2^(n-1) colourings (leaf 0 fixed), 512 at a time, exact integers, no formulas.
// For a pair T, S whose lengths differ by at most 1 at every colouring (true for a single NNI).
// Prints  A = sum over pairs i<j of  (sum_{t(x)=k} x_i x_j) * (sum_x (s-t)(x) x_i x_j),  the sign of C_2,
// and the lead  sum_{t(x)=k} (s-t)(x).   usage: brute n k T S
#include <bits/stdc++.h>
#include <immintrin.h>
#include <thread>
using namespace std;
typedef __m512i V; typedef long long ll;
int n, k;
struct Node { int l, r; };                       // children; leaves are 0..n-1, inner nodes n..
struct Tree { vector<Node> nd; int top; };       // nd in postorder, root = (leaf 0, top)
int parse(const string& s, size_t& p, Tree& t) {
    while (s[p] == ' ' || s[p] == ',') p++;
    if (s[p] == '(') { p++; int l = parse(s, p, t), r = parse(s, p, t); while (s[p] != ')') p++; p++;
        t.nd.push_back({l, r}); return n + (int)t.nd.size() - 1; }
    int v = 0; while (isdigit(s[p])) v = 10 * v + s[p++] - '0'; return v;
}
inline V AND(V a, V b) { return _mm512_and_si512(a, b); }
inline V OR(V a, V b) { return _mm512_or_si512(a, b); }
inline V XOR(V a, V b) { return _mm512_xor_si512(a, b); }
inline V NOT(V a) { return _mm512_ternarylogic_epi64(a, a, a, 0x55); }
void length(const Tree& t, const V* leaf, V* bits) {   // bit-sliced Fitch: set contains 1 / contains 0
    V one[128], zero[128]; for (int i = 0; i < n; i++) { one[i] = leaf[i]; zero[i] = NOT(leaf[i]); }
    for (int b = 0; b < 5; b++) bits[b] = _mm512_setzero_si512();
    for (size_t q = 0; q < t.nd.size(); q++) { int l = t.nd[q].l, r = t.nd[q].r, o = n + q;
        V a = AND(one[l], one[r]), z = AND(zero[l], zero[r]), un = NOT(OR(a, z));
        one[o] = OR(a, un); zero[o] = OR(z, un);
        V c = un; for (int b = 0; b < 5; b++) { V nc = AND(bits[b], c); bits[b] = XOR(bits[b], c); c = nc; } }
}
int main(int, char** v) {
    n = atoi(v[1]); k = atoi(v[2]); Tree T, S; size_t p = 0; parse(v[3], p, T); p = 0; parse(v[4], p, S);
    const int P = n * (n - 1) / 2, TH = 4; vector<vector<ll>> cw(TH, vector<ll>(P)), cp = cw, cm = cw; vector<array<ll,4>> tot(TH);
    const unsigned long long blocks = 1ull << (n - 1 - 9); vector<thread> th; atomic<bool> bad{false};
    static const unsigned long long pat[6] = {0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
    for (int q = 0; q < TH; q++) th.emplace_back([&, q] {
        V leaf[64], tb[5], sb[5]; leaf[0] = _mm512_set1_epi64(-1); auto& W = cw[q]; auto& Pp = cp[q]; auto& Pm = cm[q]; tot[q] = {0,0,0,0};
        for (int i = 0; i < 6; i++) leaf[1 + i] = _mm512_set1_epi64(pat[i]);
        for (int i = 0; i < 3; i++) { ll a[8]; for (int j = 0; j < 8; j++) a[j] = (j >> i & 1) ? -1 : 0; leaf[7 + i] = _mm512_loadu_si512(a); }
        vector<V> aw(P, _mm512_setzero_si512()), ap = aw, am = aw;
        for (unsigned long long b = q; b < blocks; b += TH) {
            for (int i = 10; i < n; i++) leaf[i] = _mm512_set1_epi64((b >> (i - 10) & 1) ? -1 : 0);
            length(T, leaf, tb); length(S, leaf, sb);
            V lev = _mm512_set1_epi64(-1); for (int i = 0; i < 5; i++) lev = AND(lev, (k >> i & 1) ? tb[i] : NOT(tb[i]));
            // s - t in {-1,0,1}: plus where s = t+1, minus where t = s+1
            V c = _mm512_set1_epi64(-1), d = c, plus = c, minus = c;
            for (int i = 0; i < 5; i++) { V x = XOR(tb[i], c); plus = AND(plus, NOT(XOR(x, sb[i]))); c = AND(c, tb[i]);
                V y = XOR(sb[i], d); minus = AND(minus, NOT(XOR(y, tb[i]))); d = AND(d, sb[i]); }
            V diff = _mm512_setzero_si512(); for (int i = 0; i < 5; i++) diff = OR(diff, XOR(tb[i], sb[i]));
            if (_mm512_test_epi64_mask(diff, NOT(OR(plus, minus)))) bad = true;
            auto pc = [](V x) { return _mm512_reduce_add_epi64(_mm512_popcnt_epi64(x)); };
            tot[q][0] += pc(lev); tot[q][1] += pc(plus); tot[q][2] += pc(minus); tot[q][3] += pc(AND(lev, plus)) - pc(AND(lev, minus));
            int o = 0; for (int i = 0; i < n; i++) for (int j = 0; j < i; j++, o++) { V x = XOR(leaf[i], leaf[j]);
                aw[o] = _mm512_add_epi64(aw[o], _mm512_popcnt_epi64(AND(lev, x)));
                ap[o] = _mm512_add_epi64(ap[o], _mm512_popcnt_epi64(AND(plus, x)));
                am[o] = _mm512_add_epi64(am[o], _mm512_popcnt_epi64(AND(minus, x))); }
        }
        for (int o = 0; o < P; o++) { W[o] = _mm512_reduce_add_epi64(aw[o]); Pp[o] = _mm512_reduce_add_epi64(ap[o]); Pm[o] = _mm512_reduce_add_epi64(am[o]); }
    });
    for (auto& x : th) x.join();
    if (bad) { puts("lengths differ by more than 1, not applicable"); return 1; }
    ll t0 = 0, t1 = 0, t2 = 0, lead = 0; for (auto& a : tot) { t0 += a[0]; t1 += a[1]; t2 += a[2]; lead += a[3]; }
    __int128 A = 0; for (int o = 0; o < P; o++) { ll a = 0, b = 0, c = 0; for (int q = 0; q < TH; q++) { a += cw[q][o]; b += cp[q][o]; c += cm[q][o]; }
        A += (__int128)(t0 - 2 * a) * ((t1 - 2 * b) - (t2 - 2 * c)); }
    // leaf 0 was fixed: both sums double
    A *= 4; bool neg = A < 0; if (neg) A = -A; string s; do { s += char('0' + int(A % 10)); A /= 10; } while (A); if (neg) s += '-'; reverse(s.begin(), s.end());
    printf("n=%d k=%d  |A_k(T)| = %lld  lead = %lld  C_2 * 4^n = %s\n", n, k, 2 * t0, 2 * lead, s.c_str());
}
