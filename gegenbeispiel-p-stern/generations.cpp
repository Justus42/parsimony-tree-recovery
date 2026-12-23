// Search for small e among very large pairs: each generation glues the best pairs of the previous ones.
//
// Usage: generations keep2 keep3 generations seconds seed      (long double; 100 to about 10^12 leaves)
#define LONG
#include "state.h"
#include <random>
int main(int argc, char** argv) {
    int K2 = atoi(argv[1]), K3 = atoi(argv[2]), G = atoi(argv[3]); double limit = atof(argv[4]); mt19937_64 rng(atoi(argv[5]));
    init_tables();
    auto t0 = chrono::steady_clock::now(); auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<unique_ptr<Node>> store; vector<const Node*> blocks, pool;
    auto add = [&](const St& s, long long n, int type, const Node* p, const Node* q, const Node* r, bool triv) {
        auto x = make_unique<Node>(); x->s = s; x->n = n; x->type = type; x->p = p; x->q = q; x->r = r; x->trivial = triv; store.push_back(move(x)); return store.back().get(); };
    { St s; memset(&s, 0, sizeof s); D t = -(D)1 / 3; for (int c : {0, 4}) { s.m[c][0] = .5; s.m[c][1] = .5 * t; s.m[c][2] = .5 * t * t; }
      const Node* one = add(s, 1, 0, nullptr, nullptr, nullptr, true); const Node* cur = one; blocks.push_back(one);
      for (int d = 2; d <= 14; d++) { St z; join(cur->s, one->s, z); normalise(z, d); cur = add(z, d, 1, cur, one, nullptr, true); if (d <= 6 || d >= 13) blocks.push_back(cur); }
      for (int i = 0; i < 20; i++) { St z; join(cur->s, cur->s, z); normalise(z, 2 * cur->n); cur = add(z, 2 * cur->n, 1, cur, cur, nullptr, true); if (i % 5 == 4) blocks.push_back(cur); } }
    pool = blocks;
    int NC = blocks.size() + 2; D record = 1e9;
    for (int g = 0; g < G && secs() < limit; g++) {
        struct Job { int type; const Node *p, *q, *r; };
        vector<Job> jobs; int P = pool.size();
        for (int i = 0; i < P; i++) for (int j = i; j < P; j++) if (!(pool[i]->trivial && pool[j]->trivial)) jobs.push_back({1, pool[i], pool[j], nullptr});
        // exchanges: common blocks and the K3 best, plus a random sample of all others
        vector<const Node*> few = blocks; for (int i = 0, c = 0; i < P && c < K3; i++) if (!pool[i]->trivial) few.push_back(pool[i]), c++;
        for (auto p : few) for (auto q : few) for (auto r : few) if (q != r) jobs.push_back({2, p, q, r});
        for (size_t i = 0, m = jobs.size() / 2; i < m; i++) jobs.push_back({2, pool[rng() % P], pool[rng() % P], pool[rng() % P]});
        vector<vector<pair<D, int>>> val(NC); vector<vector<D>> e(NC, vector<D>(jobs.size(), 1e9));
        #pragma omp parallel for schedule(dynamic, 64)
        for (size_t i = 0; i < jobs.size(); i++) {
            const Job& b = jobs[i]; St s; long long n = b.p->n + b.q->n + (b.r ? b.r->n : 0);
            if (n > 1000000000000ll) continue;
            if (b.type == 1) join(b.p->s, b.q->s, s); else exchange(b.p->s, b.q->s, b.r->s, s);
            normalise(s, n);
            for (int c = 0; c < NC; c++) {
                D u, v; int B = blocks.size();
                if (c < B) { if (n + blocks[c]->n < 100) continue; close_pair(s, blocks[c]->s, n + blocks[c]->n, u, v); }
                else if (c == B) { if (2 * n < 100) continue; close_pair(s, s, 2 * n, u, v); }
                else { St z, y; join(s, s, z); normalise(z, 2 * n); join(z, z, y); normalise(y, 4 * n); close_pair(y, y, 8 * n, u, v); }
                if (v > 1e-7) e[c][i] = u / v;
            }
        }
        vector<const Node*> next = blocks; set<pair<long long, long long>> seen;
        vector<vector<int>> ord(NC);
        for (int c = 0; c < NC; c++) { ord[c].resize(jobs.size()); for (size_t i = 0; i < jobs.size(); i++) ord[c][i] = i;
            size_t m = min<size_t>(jobs.size(), 4 * K2); partial_sort(ord[c].begin(), ord[c].begin() + m, ord[c].end(), [&](int a, int b) { return e[c][a] < e[c][b]; }); ord[c].resize(m); }
        D gmin = 1e9; int gj = -1;
        for (int c = 0; c < NC; c++) if (e[c][ord[c][0]] < gmin) { gmin = e[c][ord[c][0]]; gj = ord[c][0]; }
        for (int k = 0; k < 4 * K2 && (int)next.size() < K2; k++) for (int c = 0; c < NC && (int)next.size() < K2; c++) {
            if (k >= (int)ord[c].size()) continue;
            int i = ord[c][k]; if (e[c][i] > 1e8) continue;
            pair<long long, long long> key(llround(e[0][i] * 1e8), llround(e[NC - 1][i] * 1e8)); if (!seen.insert(key).second) continue;
            const Job& b = jobs[i]; St s; long long n = b.p->n + b.q->n + (b.r ? b.r->n : 0);
            if (b.type == 1) join(b.p->s, b.q->s, s); else exchange(b.p->s, b.q->s, b.r->s, s);
            normalise(s, n); next.push_back(add(s, n, b.type, b.p, b.q, b.r, false));
        }
        for (auto x : pool) if (!x->trivial && (int)next.size() < K2 + K2 / 2 && rng() % 2) next.push_back(x);
        printf("generation %d jobs %zu smallest e %.6Lf (glued part has %lld leaves, type %d) %.0fs%s\n", g, jobs.size(), (long double)gmin, jobs[gj].p->n + jobs[gj].q->n + (jobs[gj].r ? jobs[gj].r->n : 0), jobs[gj].type, secs(), gmin < record ? " *" : "");
        fflush(stdout); record = min(record, gmin); pool = next;
    }
}
