#include <vector>
// One- and two-vertex extensions of arbitrary graphs through order eleven.
// Compile geng.c with WORDSIZE=32, OUTPROC=extension and SUMMARY=totals.
// Rows in the callback use the nauty high-bit-first convention. Our masks
// use the low bits in reverse vertex order. This is just a relabelling.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace {
using Bits = unsigned;
using Count = unsigned long long;
static_assert(sizeof(Bits) == 4);
constexpr int limit = 13;
static Count seeds, systems, selected, lines, emitted;
static int extra;
int wt(Bits x) { return __builtin_popcount(x); }
int first(Bits x) { return __builtin_ctz(x); }
int odd(Bits x) { return __builtin_parity(x); }
struct Line {
    using Z = std::int64_t;
    Z d[limit];
    int pivot = 0;
    bool accepts(int n, const Z *v) {
        if (!pivot) {
            int j = 1;
            while (j < n && v[j] == v[0]) ++j;
            if (j == n) return true;
            pivot = j;
            for (int i = 0; i < n; ++i) d[i] = v[i] - v[0];
            return true;
        }
        for (int i = 1; i < n; ++i)
            if (__int128(d[pivot]) * (v[i] - v[0]) !=
                __int128(d[i]) * (v[pivot] - v[0])) return false;
        return true;
    }
};

// The diagonal entries of A^r for r <= 12 are bounded by 12^12.
void screen(FILE *out, const Bits *a, int n) {
    Line h;
    using Z = Line::Z;
    Z v[limit];
    for (int i = 0; i < n; ++i) v[i] = wt(a[i]);
    h.accepts(n, v);
    for (int i = 0; i < n; ++i) {
        int t = 0;
        for (Bits z = a[i]; z; z &= z-1) t += wt(a[i] & a[first(z)]);
        v[i] = t;
    }
    if (!h.accepts(n, v)) return;
    ++lines;
    Z work[2][limit][limit];
    auto cur = work[0], next = work[1];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            cur[i][j] = wt(a[i] & a[j]);
    for (int r = 4; r < n; ++r) {
        if (r & 1) {
            for (int i = 0; i < n; ++i)
                for (int j = 0; j <= i; ++j) {
                    Z t = 0;
                    for (Bits z = a[i]; z; z &= z-1) t += cur[j][first(z)];
                    next[i][j] = next[j][i] = t;
                }
        }
        for (int i = 0; i < n; ++i) {
            Z t = 0;
            for (int j = 0; j < n; ++j)
                t += cur[i][j] * ((r & 1) ? next[i][j] : cur[i][j]);
            v[i] = t;
        }
        if (!h.accepts(n, v)) return;
        if (r & 1) std::swap(cur, next);
    }
    Bits seen = 1, todo = 1;
    while (todo) {
        Bits more = a[first(todo)] & ~seen;
        todo = (todo & (todo - 1)) | more;
        seen |= more;
    }
    if (seen != (1u << n) - 1) return;
    ++emitted;
    // Headerless graph6, with duplicates allowed.
    std::fputc(63+n, out);
    int b = 0, used = 0;
    for (int j = 1; j < n; ++j)
        for (int i = 0; i < j; ++i) {
            b = 2*b + int(a[j] >> i & 1);
            if (++used == 6) {
                std::fputc(63+b,out);
                used = b = 0;
            }
        }
    if (used) std::fputc(63 + (b << (6-used)), out);
    if (std::fputc('\n',out) == EOF) std::abort();
}

// Column elimination. Each pivot stores its expression in the original
// columns. A zero column obtained in the process supplies a kernel vector.
struct System {
    Bits col[limit]{}, repr[limit], ker[limit];
    int dim = 0;
    System(const Bits *f, int m, int r) {
        for (int i = 0; i < m; ++i) {
            Bits v = f[i] ^ (Bits(r) << i), x = 1u << i;
            while (v && col[first(v)]) {
                int j = first(v);
                x ^= repr[j];
                v ^= col[j];
            }
            if (v) {
                col[first(v)] = v;
                repr[first(v)] = x;
            } else ker[dim++] = x;
        }
    }
    template<class T> void solve(Bits rhs, T use) const {
        Bits h = 0;
        while (rhs) {
            int j = first(rhs);
            if (!col[j]) return;
            h ^= repr[j];
            rhs ^= col[j];
        }
        use(h);
        for (Bits v = 1; v < (1u << dim); ++v) {
            h ^= ker[first(v)]; // Binary reflected Gray code.
            use(h);
        }
    }
};

// Delete a vertex of minimum degree. f is the adjacency of the seed,
// u is its degree parity vector, h that of the old vertices in the extension.
// x = u + h, k = |x| mod 2. Theorem P requires
// (f + (s+k)I)h = k u + p 1 for some s,p in {0,1}.
void one(FILE *out, const Bits *f, int m, Bits u, int lo) {
    const Bits all = (1u << m)-1;
    for (int r : {0,1}) {
        System sys(f,m,r);
        for (int k : {0,1})
            for (int p : {0,1}) {
                if ((m+1)%2 && p) continue;
                sys.solve((k ? u : 0) ^ (p ? all : 0), [&](Bits h) {
                    Bits x = h ^ u;
                    int deg = wt(x);
                    if (!deg || deg > lo+1 || (deg & 1) != k) return;
                    ++systems;
                    Bits a[limit];
                    for (int i = 0; i < m; ++i) {
                        a[i] = f[i] | (((x >> i) & 1) << m);
                        if (wt(a[i]) < deg) return;
                    }
                    ++selected;
                    a[m] = x;
                    screen(out,a,m+1);
                });
            }
    }
}

// For odd n delete the two smallest degrees in the larger parity class.
// z is the xor of their attachments x,y. Build lists grouped by z and
// |x| mod 2 and sorted by max(|x|,|y|). Only even |z| can occur.
struct Choices {
    std::vector<unsigned short> x;
    int end[limit]{};
};
static Choices tab[1u<<11][2];
void tables(int m) {
    const Bits all = (1u<<m)-1;
    for (Bits z = 0; z <= all; ++z) if (!odd(z))
        for (int b : {0,1}) {
            auto &t = tab[z][b];
            for (int j = 0; j <= m; ++j) {
                for (Bits x = 0; x <= all; ++x) {
                    Bits y = x ^ z;
                    if (x <= y && odd(x) == b && std::max(wt(x),wt(y)) == j)
                        t.x.push_back(x);
                }
                t.end[j] = int(t.x.size());
            }
        }
}

struct Seed {
    const Bits *f;
    int n, deg[limit], tri[limit], edges;
    bool ready;
    void prepare() {
        int twice = 0;
        for (int i = 0; i < n; ++i) {
            twice += deg[i] = wt(f[i]);
            int count = 0;
            for (Bits z = f[i]; z; z &= z-1) count += wt(f[i] & f[first(z)]);
            tri[i] = count / 2;
        }
        edges = twice / 2;
        ready = true;
    }
    // Check collinearity for old vertices, using just their degrees
    // and number of incident triangles in the completed graph.
    bool line(Bits x, Bits y, int e) const {
        int a = 0, b = 0, d = 0, t = 0;
        for (int i = 0; i < n; ++i) {
            int u = int(x >> i & 1), v = int(y >> i & 1);
            int D = deg[i] + u + v;
            int T = tri[i] + u*wt(x & f[i]) + v*wt(y & f[i]) + e*u*v;
            if (!i) { d = D; t = T; continue; }
            if (!a && !b) {
                a = D-d;
                b = T-t;
            } else if (a*(T-t) != b*(D-d)) return false;
        }
        return true;
    }
    void extend(FILE *out, Bits h, Bits z, int k, int p) {
        const int m = n;
        if (odd(h) || odd(z)) return;
        // At orders at least eleven the graph must have trivial
        // automorphism group. Equal attachments would be twins.
        if (!z && m >= 9) return;
        const Bits same = k ? h : (((1u<<m)-1) ^ h);
        if (2*(wt(same)+2) <= m+2) return;
        if (!ready) prepare();
        ++systems;
        int bound = m+1;
        for (Bits v = same; v; v &= v-1) {
            int i = first(v);
            bound = std::min(bound,deg[i]+2-int(z >> i & 1));
        }
        // Coefficient of X^(n-2), with n the full order, from Theorem P.
        const int e = (edges + p*((m+1)/2)) & 1;
        int maxWt = std::min(m,bound-e);
        if (maxWt < 0) return;
        const auto &q = tab[z][k^e];
        int length = q.end[maxWt];
        for (int j = 0; j < length; ++j) {
            Bits x = q.x[j], y = x ^ z;
            if (odd(x & h) != (k & (p^e))) continue;
            if (!line(x,y,e)) continue;
            if (!(wt(x)+e) || !(wt(y)+e)) continue;
            Bits a[limit];
            int cutoff = std::max(wt(x),wt(y))+e;
            bool ok = true;
            for (int i = 0; i < m; ++i) {
                a[i] = f[i] | ((x>>i&1)<<m) | ((y>>i&1)<<(m+1));
                if ((same>>i&1) && wt(a[i]) < cutoff) { ok = false; break; }
            }
            if (!ok) continue;
            ++selected;
            a[m] = x | (Bits(e) << (m+1));
            a[m+1] = y | (Bits(e) << m);
            screen(out,a,m+2);
        }
    }
};

void two(FILE *out, const Bits *f, int m, Bits u) {
    if (seeds == 1) tables(m);
    Seed w{f,m,{}, {},0,false};
    for (int r : {0,1}) {
        System sys(f,m,r);
        for (int k : {0,1})
            sys.solve(k ? u : 0, [&](Bits h) {
                w.extend(out,h,h^u,k,r^k);
            });
    }
}

} // namespace

extern "C" void extension(FILE *out, Bits *g, int m) {
    if (m < 2 || m > 11) std::abort();
    if (!seeds) {
        const char *s = std::getenv("A57_ADD");
        if (!s || (std::strcmp(s,"1") && std::strcmp(s,"2"))) std::abort();
        extra = std::atoi(s);
        if (extra == 2 && !(m%2)) std::abort();
    }
    if ((++seeds % 10000000u) == 0)
        std::fprintf(stderr,"progress %llu seeds, %llu emitted\n", seeds, emitted);
    Bits f[limit], u = 0;
    int lo = m;
    for (int i = 0; i < m; ++i) {
        f[i] = g[m-1-i] >> (32-m);
        lo = std::min(lo,wt(f[i]));
        u |= Bits(odd(f[i])) << i;
    }
    if (extra == 1) one(out,f,m,u,lo);
    else two(out,f,m,u);
}
extern "C" void totals(Count n, double) {
    if (seeds != n || std::fflush(stdout) || std::ferror(stdout)) std::abort();
    std::fprintf(stderr,"totals %llu %llu %llu %llu %llu\n",
                 seeds, systems, selected, lines, emitted);
}
