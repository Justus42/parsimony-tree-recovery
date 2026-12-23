// All blueprint pairs (T,S) on m labelled leaves, T != S, without a common cherry,
// up to simultaneous relabelling.  T runs over one tree per shape, S over all labelled
// trees; the orbits of Aut(T) on the trees S are listed explicitly.
// A tree is the sorted list of its non-trivial splits (bitmask of the side without leaf 0).
// Output: per class one line "T-splits ; S-splits".
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
typedef vector<int> Tree;
int m, FULL;

// insert leaf v into every edge of a tree on leaves 0..v-1 (all edges, trivial ones included)
static vector<Tree> grow(const Tree& t, int v) {
    vector<int> edges(t);
    for (int i = 1; i < v; i++) edges.push_back(1 << i);
    edges.push_back((1 << v) - 2);                       // pendant edge of leaf 0
    vector<Tree> out;
    for (int e : edges) {                                // e: side away from leaf 0
        set<int> s;
        for (int f : t) {
            if ((f & e) == e && f != e) s.insert(f | 1 << v);   // f strictly above e
            else if (f != e) s.insert(f);
        }
        // edge e is subdivided: lower part keeps e, upper part is e + v
        for (int f : {e, e | 1 << v}) {
            int size = __builtin_popcount(f);
            if (size >= 2 && size <= v + 1 - 2) s.insert(f);
        }
        out.push_back(Tree(s.begin(), s.end()));
    }
    return out;
}
static Tree relabel(const Tree& t, const vector<int>& p) {
    Tree r;
    for (int f : t) {
        int g = 0;
        for (int i = 0; i < m; i++) if (f >> i & 1) g |= 1 << p[i];
        if (g & 1) g = FULL ^ g;
        r.push_back(g);
    }
    sort(r.begin(), r.end());
    return r;
}
static set<int> cherries(const Tree& t) {
    set<int> c;
    for (int f : t) for (int g : {f, FULL ^ f}) if (__builtin_popcount(g) == 2) c.insert(g);
    return c;
}
int main(int argc, char** argv) {
    m = atoi(argv[1]); FULL = (1 << m) - 1;
    vector<Tree> all{Tree{}};
    for (int v = 3; v < m; v++) {
        vector<Tree> next;
        for (auto& t : all) for (auto& u : grow(t, v)) next.push_back(u);
        all.swap(next);
    }
    map<Tree, int> index;
    for (size_t i = 0; i < all.size(); i++) index[all[i]] = i;
    if (index.size() != all.size()) { puts("duplicate trees"); return 1; }
    for (auto& t : all) if ((int)t.size() != m - 3) { puts("bad tree"); return 1; }

    vector<char> shape_done(all.size(), 0);
    long classes = 0, labelled = 0;
    int shapes = 0;
    for (size_t i = 0; i < all.size(); i++) if (!shape_done[i]) {
        shapes++;
        const Tree& T = all[i];
        vector<vector<int>> aut;
        vector<int> p(m);
        iota(p.begin(), p.end(), 0);
        do {
            Tree r = relabel(T, p);
            shape_done[index.at(r)] = 1;
            if (r == T) aut.push_back(p);
        } while (next_permutation(p.begin(), p.end()));
        set<int> ct = cherries(T);
        vector<char> seen(all.size(), 0);
        for (size_t j = 0; j < all.size(); j++) if (!seen[j]) {
            bool common = false;
            for (int c : cherries(all[j])) if (ct.count(c)) common = true;
            if (common) { seen[j] = 1; continue; }       // includes S = T
            classes++;
            for (auto& q : aut) {
                int k = index.at(relabel(all[j], q));
                if (!seen[k]) { seen[k] = 1; labelled++; }
            }
            for (int f : T) printf("%d ", f);
            printf(";");
            for (int f : all[j]) printf(" %d", f);
            puts("");
        }
        fprintf(stderr, "m=%d shape %d: |Aut|=%zu\n", m, shapes, aut.size());
    }
    fprintf(stderr, "m=%d trees=%zu shapes=%d classes=%ld (labelled S covered: %ld)\n",
            m, all.size(), shapes, classes, labelled);
}
