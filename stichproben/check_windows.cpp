// Finite check behind Lemma 5 of BEWEIS.md (a block i deep inside a chain of both trees, with different neighbours).
// g++ -O2 -std=c++17 -o /tmp/win check_windows.cpp ; /tmp/win 2 ; /tmp/win 3 ; /tmp/win 4
// T has the blocks 0..r-1 on one side of i (0 nearest) and r..2r-1 on the other side (r nearest).  S has 2r positions around i in
// the same numbering; mp[s] is the T-position of the block sitting there, or -1 if that block is not in the T-window.
// For every injection mp with different neighbour pairs {0,r} we look for colours of all these blocks such that the message
// arriving at i does not depend on anything outside the window, in T and in S, and differs between T and S.
// r = 2 and r = 3 have cases without such a colouring, so the program can report failure.  r = 4 must report 0.
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
int r; vector<int> mp, tmsg; long long cases = 0, bad = 0;
int join(int a, int b) { return !a ? b : !b ? a : a == b ? a : 0; }               // 0 = *, 1 = a, 2 = b
int forced(const int* c) {                                                       // message at i, or -1 if it depends on the outside
    int res = -2;
    for (int m = 0; m < 3; m++) for (int q = 0; q < 3; q++) {
        int L = m, R = q; for (int p = r - 1; p >= 0; p--) { L = join(L, c[p]); R = join(R, c[r + p]); }
        int M = join(L, R); if (res == -2) res = M; else if (res != M) return -1;
    }
    return res;
}
bool has_test() {
    vector<int> fr; int c[16]; for (int s = 0; s < 2 * r; s++) if (mp[s] < 0) fr.push_back(s);
    for (int x = 0; x < 1 << 2 * r; x++) if (tmsg[x] >= 0) for (int y = 0; y < 1 << fr.size(); y++) {
        for (int s = 0; s < 2 * r; s++) if (mp[s] >= 0) c[s] = 1 + (x >> mp[s] & 1);
        for (size_t f = 0; f < fr.size(); f++) c[fr[f]] = 1 + (y >> f & 1);
        int g = forced(c); if (g >= 0 && g != tmsg[x]) return true;
    }
    return false;
}
void rec(int s, int used) {
    if (s == 2 * r) {
        if ((mp[0] == 0 && mp[r] == r) || (mp[0] == r && mp[r] == 0)) return;    // same neighbours
        cases++; if (!has_test()) bad++; return;
    }
    mp[s] = -1; rec(s + 1, used);
    for (int p = 0; p < 2 * r; p++) if (!(used >> p & 1)) { mp[s] = p; rec(s + 1, used | 1 << p); }
}
int main(int, char** v) {
    r = atoi(v[1]); mp.resize(2 * r); tmsg.resize(1 << 2 * r); int c[16];
    for (int x = 0; x < 1 << 2 * r; x++) { for (int s = 0; s < 2 * r; s++) c[s] = 1 + (x >> s & 1); tmsg[x] = forced(c); }
    rec(0, 0); printf("r=%d cases=%lld without test colouring=%lld\n", r, cases, bad);
}
