// Search for pairs (T,S) with small excess e among pairs glued from many small rearrangements, size by size.
//
// Usage: beam N keep3 keep2 seconds [doublings]      compile with -DLONG for doublings (long double)
#include "state.h"
int exchanges(const Node* x) { return x->type == 0 ? 0 : exchanges(x->p) + exchanges(x->q) + (x->type == 2 ? 1 + exchanges(x->r) : 0); }

int main(int argc, char** argv) {
    int N = atoi(argv[1]), K3 = atoi(argv[2]), K2 = atoi(argv[3]); double limit = atof(argv[4]);
    init_tables();
    auto t0 = chrono::steady_clock::now(); auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<vector<unique_ptr<Node>>> best(N + 1);
    vector<St> block(N + 200);
    { St s; memset(&s, 0, sizeof s); D t = -(D)1 / 3; for (int c : {0, 4}) { s.m[c][0] = .5; s.m[c][1] = .5 * t; s.m[c][2] = .5 * t * t; }
      auto x = make_unique<Node>(); x->s = s; x->n = 1; x->type = 0; x->p = x->q = x->r = nullptr; x->trivial = true; best[1].push_back(move(x)); block[1] = s;
      for (int d = 2; d < (int)block.size(); d++) join(block[d - 1], block[1], block[d]); }
    vector<int> ctx{1, 2, 3, 4, 5, 6, 9, 12, 40, 41};
    vector<D> lam{0.0, 0.1, 0.17, 0.19, 0.2, 0.21};
    D record = 1e9;
    for (int n = 2; n <= N && secs() < limit; n++) {
        struct Cand { D val; int type; const Node *p, *q, *r; };
        int nc = ctx.size() * (1 + lam.size()), keepc = max(2, K2 / 8);
        vector<vector<pair<D, Cand>>> top(nc);
        struct Job { int type; const Node *p, *q, *r; };
        vector<Job> jobs;
        for (int a = 1; 2 * a <= n; a++) for (size_t i = 0; i < best[a].size() && (int)i < K2; i++) for (size_t j = (2 * a == n ? i : 0); j < best[n - a].size() && (int)j < K2; j++)
            jobs.push_back({1, best[a][i].get(), best[n - a][j].get(), nullptr});
        for (int a = 1; a <= n - 2; a++) for (int b = 1; a + b < n; b++) { int c = n - a - b; if (c < b) break;     // q, r play the same role up to swapping T and S
            for (size_t i = 0; i < best[a].size() && (int)i < K3; i++) for (size_t j = 0; j < best[b].size() && (int)j < K3; j++) for (size_t k = 0; k < best[c].size() && (int)k < K3; k++) {
                jobs.push_back({2, best[a][i].get(), best[b][j].get(), best[c][k].get()});
                jobs.push_back({2, best[a][i].get(), best[c][k].get(), best[b][j].get()});
            } }
        D recN = 1e9; Cand recc{}; int recctx = 0;
        #pragma omp parallel
        {
            vector<vector<pair<D, Cand>>> loc(nc); D rN = 1e9; Cand rc{}; int rctx = 0;
            auto cmp = [](const pair<D, Cand>& a, const pair<D, Cand>& b) { return a.first < b.first; };
            #pragma omp for schedule(dynamic, 64)
            for (size_t i = 0; i < jobs.size(); i++) {
                const Job& jb = jobs[i]; St s;
                if (jb.type == 1) { if (jb.p->trivial && jb.q->trivial) continue; join(jb.p->s, jb.q->s, s); } else exchange(jb.p->s, jb.q->s, jb.r->s, s);
                for (size_t c = 0; c < ctx.size(); c++) {
                    D a, b; close_pair(s, block[ctx[c]], n + ctx[c], a, b);
                    if (b < 1e-9) continue;
                    D e = a / b;
                    if (e < rN && n + ctx[c] >= 9) { rN = e; rc = {e, jb.type, jb.p, jb.q, jb.r}; rctx = ctx[c]; }
                    for (size_t l = 0; l <= lam.size(); l++) {
                        D v = l == 0 ? e : a - lam[l - 1] * b; auto& h = loc[c * (1 + lam.size()) + l];
                        if ((int)h.size() < 3 * keepc || v < h.front().first) {
                            h.push_back({v, {v, jb.type, jb.p, jb.q, jb.r}}); push_heap(h.begin(), h.end(), cmp);
                            if ((int)h.size() > 3 * keepc) { pop_heap(h.begin(), h.end(), cmp); h.pop_back(); }
                        }
                    }
                }
            }
            #pragma omp critical
            { for (int c = 0; c < nc; c++) top[c].insert(top[c].end(), loc[c].begin(), loc[c].end()); if (rN < recN) { recN = rN; recc = rc; recctx = rctx; } }
        }
        // the identical pair first, then round robin over the criteria, without repeated states
        { auto x = make_unique<Node>(); x->s = block[n]; x->n = n; x->type = 1; x->p = best[n - 1][0].get(); x->q = best[1][0].get(); x->r = nullptr; x->trivial = true; best[n].push_back(move(x)); }
        for (auto& h : top) sort(h.begin(), h.end(), [](const pair<D, Cand>& a, const pair<D, Cand>& b) { return a.first < b.first; });
        set<vector<long long>> seen;
        for (int k = 0; k < 3 * keepc && (int)best[n].size() < K2; k++) for (int c = 0; c < nc && (int)best[n].size() < K2; c++) {
            if (k >= (int)top[c].size()) continue;
            const Cand& q = top[c][k].second; auto x = make_unique<Node>();
            if (q.type == 1) join(q.p->s, q.q->s, x->s); else exchange(q.p->s, q.q->s, q.r->s, x->s);
            vector<long long> key; for (int i = 0; i < 9; i++) for (int j = 3; j < 6; j++) key.push_back(llround(x->s.m[i][j] * 1e9));
            if (!seen.insert(key).second) continue;
            x->n = n; x->type = q.type; x->p = q.p; x->q = q.q; x->r = q.r; x->trivial = false; best[n].push_back(move(x));
        }
        // close kept states with each other as well
        for (int a = 1; a <= n; a++) for (auto& x : best[a]) for (auto& y : best[n]) {
            if (x->trivial && y->trivial) continue; if (a + n < 9) continue;
            D u, v; close_pair(x->s, y->s, a + n, u, v);
            if (v > 1e-9 && u / v < record - 1e-9) {
                record = u / v; int nx = 0; string T1, S1, T2, S2; label(x.get(), nx, T1, S1); label(y.get(), nx, T2, S2);
                printf("record e %.6f n %d exchanges %d", record, a + n, exchanges(x.get()) + exchanges(y.get()));
                if (a + n <= 130) printf(" T (%s,%s) S (%s,%s)", T1.c_str(), T2.c_str(), S1.c_str(), S2.c_str());
                puts("");
            }
        }
        D eb = 1e9; if (recc.p) eb = recN;
        if (argc > 5) {                             // repeated doubling P -> (P,P), argv[5] times
            vector<pair<D, string>> out;
            for (auto& x : best[n]) if (!x->trivial) {
                St a = x->s, b; long long m = n; D e = 0, e1 = 0, e2 = 0;
                for (int h = 0; h < atoi(argv[5]); h++) { D u, v; close_pair(a, a, 2 * m, u, v); e2 = e1; e1 = e; e = u / v; join(a, a, b); a = b; m *= 2; normalise(a, m); }
                int nx = 0; string T, S; label(x.get(), nx, T, S);
                char buf[200]; snprintf(buf, 200, "%.6Lf (previous %.6Lf, factor %.4Lf)", (long double)e, (long double)e1, (long double)((e - e1) / (e1 - e2)));
                out.push_back({e, string(buf) + " T " + T + " S " + S});
            }
            sort(out.begin(), out.end());
            for (int i = 0; i < 2 && i < (int)out.size(); i++) printf("doubled, start size %d: %s\n", n, out[i].second.c_str());
        }
        if (recc.p) {                                // best pair of this size, in the format of glue_exact.py pairs
            Node x; x.type = recc.type; x.p = recc.p; x.q = recc.q; x.r = recc.r; int nx = 0; string T, S; label(&x, nx, T, S);
            string b = to_string(nx++); for (int d = 1; d < recctx; d++) b = "(" + b + "," + to_string(nx++) + ")";
            printf("PAIR %d -1 0 (%s,%s) (%s,%s)\n", n + recctx, T.c_str(), b.c_str(), S.c_str(), b.c_str());
        }
        printf("size %d jobs %zu kept %zu smallest e closed with a common block: %.6f (total n %d) %.0fs\n", n, jobs.size(), best[n].size(), eb, n + recctx, secs());
        fflush(stdout);
    }
}
