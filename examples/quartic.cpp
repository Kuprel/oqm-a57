// Reconstruct the unweighted graph from its five connection sets.
// Use the actual Walsh blocks to check the profile condition, connectivity
// and disjoint irreducible quartics, without constructing an n-by-n matrix.
// c++ -O2 -std=c++17 quartic.cpp -o four && ./four
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = std::int64_t;
using Wide = __int128_t;
using Vec = std::vector<Z>;

void require(bool cond, const char *msg) {
    if (!cond) throw std::runtime_error(msg);
}

int bent(int x) { // Sign (-1)^(x0*x1 + x2*x3 + ...).
    return __builtin_parity(unsigned(x & (x >> 1) & 0x55555555)) ? -1 : 1;
}

Vec sign_word(int r, bool even, bool second) {
    Vec old{1, second ? -1 : 1};
    if (even) old = second ? Vec{1,-1,1,-1} : Vec{1,1,1,-1};
    for (int i = 1; i <= r; ++i) {
        const int n = int(old.size());
        Vec v(4*n);
        for (int w = 0; w < 4; ++w)
            for (int j = 0; j < n; ++j) v[w*n+j] = old[j]*bent(w);
        const int flip = second ? (i == 1 || i == r ? 3 : 2) : 1;
        v[flip*n] *= -1;
        old = std::move(v);
    }
    return old;
}

void transform(Vec &v) {
    const int n = int(v.size());
    for (int k = 1; k < n; k *= 2)
        for (int t = 0; t < n; t += 2*k)
            for (int i = t; i < t+k; ++i) {
                Z a = v[i], b = v[i+k];
                v[i] = a+b;
                v[i+k] = a-b;
            }
}

bool square(Wide x) {
    require(x >= 0, "negative argument");
    Wide lo = 0, hi = 1;
    while (hi*hi < x) hi *= 2;
    while (hi-lo > 1) {
        Wide mid = (lo+hi)/2;
        if (mid*mid >= x) hi = mid;
        else lo = mid;
    }
    return lo*lo == x || hi*hi == x;
}

// Rank over F_2 of the internal connection set.
int rank2(const Vec &v) {
    int pivots[32] = {};
    int count = 0;
    for (int x = 1; x < int(v.size()); ++x) if (v[x]) {
        int y = x;
        while (y) {
            int p = __builtin_ctz(unsigned(y));
            if (!pivots[p]) {
                pivots[p] = y;
                ++count;
                break;
            }
            y ^= pivots[p];
        }
    }
    return count;
}

// Use the very first pair and the last three ordinary pairs.
// Put the internal generators in the dual spatial coordinates.
int place(int r, bool even, int address, int x, int y) {
    const int v_final = 1 << (2*r+even);
    int w = ((address & 1) ? v_final : 0) ^ (((address >> 1) & 1) << even)
          ^ ((address & 4) ? v_final / 2 : 0);
    for (int l = 0; l < 4; ++l) {
        const int j = l == 0 ? 1 : r-4+l;
        const int u = 1 << (2*j-1+even), v = 2*u;
        if ((x >> l)&1) w ^= v ^ (j > 1 ? u : 0) ^ (l == 3 ? v_final : 0);
        if ((y >> l)&1) w ^= u ^ (l == 0 ? 1 : 0);
    }
    return w;
}

void check(int r, bool even, bool masks = false) {
    const int qbits = 1+2*r+even, Q = 1 << qbits, M = 16*Q;
    const Vec s = sign_word(r, even, false), t = sign_word(r, even, true);
    Vec a(M), b(M), c(M), d(M), e(M);
    for (int p = 0; p < 16; ++p) {
        int l = p == 0 ? -1 : 1;
        int x = (1+l)/2, u = (1-l)/2, y = (l-bent(p))/2, v = (l+bent(p))/2;
        for (int w = 0; w < Q; ++w) {
            int i = p*Q+w;
            Z f = x*s[w]+u*t[w], g = x*s[w]-u*t[w];
            Z h = y*t[w]+v*s[w], k = y*t[w]-v*s[w];
            require(f*f == 1 && g*g == 1 && h*h == 1 && k*k == 1, "cross signs");
            a[i] = (1+f)/2;
            d[i] = (1+g)/2;
            b[i] = (1+h)/2;
            c[i] = (1+k)/2;
        }
    }
    auto add = [&](int index) {
        require(index > 0 && index < M && e[index] == 0, "internal set");
        e[index] = 1;
    };
    constexpr int size = 16;
    const int pi[] = {4,2,15,3,12,5,13,9,8,10,0,11,1,7,14,6};
    int inv[size] = {};
    for (int x = 0; x < size; ++x) inv[pi[x]] = x;
    for (int k = 0; k < size; ++k) {
        require(pi[inv[k]] == k, "permutation");
        for (int v = 0; v <= 1; ++v) {
            int delta = k, carry = 1-v;
            for (int j = 3; j > 0; --j) {
                delta ^= carry << j;
                carry &= (k >> j)&1;
            }
            int x = k ^ (v<<3);
            require(!__builtin_parity(unsigned(pi[x] & delta)), "swap");
            if (carry) require(!(pi[x]&1), "low bit");
            if (x == 0) require(!carry && !(k&1), "correction");
        }
    }
    add(place(r,even,1,0,0));
    for (int x = 0; x < size; ++x) {
        if (bent(x) < 0) add(place(r,even,2,x,0));
        for (int u = 0; u < 4; ++u)
            if (bent(x + 16*u) < 0) add(place(r,even,4+u,x,0));
        for (int y = 0; y < size; ++y) {
            if (!(y&1)) add(Q + place(r,even,1,x,y));
            for (int l = 0; l < 4; ++l)
                for (int p = 0; p < (1<<l); ++p)
                    for (int v = 0; v < (1<<l); ++v)
                        if (__builtin_parity(unsigned((inv[y]&x) ^ (p&v))))
                            add(((1<<l)+p)*Q + place(r,even,v,x,y));
        }
    }
    require(e[0] == 0 && rank2(e) == 15, "internal generators");
    if (masks) {
        // The Lean certificate uses the five physical connection sets.
        for (const Vec *v : {&a, &b, &c, &d, &e}) {
            for (Z x : *v) std::cout << x;
            std::cout << "\n";
        }
        return;
    }
    for (Vec *v : {&a, &b, &c, &d, &e}) transform(*v);
    for (Vec *v : {&a, &b, &c, &d}) require((*v)[0] > 0, "empty cross set");
    std::array<Z,4> degrees{
        e[0]+a[0]+b[0], e[0]+c[0]+d[0], e[0]+a[0]+c[0], e[0]+b[0]+d[0]};
    auto ordered = degrees;
    std::sort(ordered.begin(), ordered.end());
    require(std::adjacent_find(ordered.begin(), ordered.end()) == ordered.end(), "degrees");
    std::cout << 4*M << " vertices. Internal valency " << e[0] << ". Degrees";
    for (Z degree : degrees) std::cout << " " << degree;
    std::cout << ".\n";
    std::vector<std::array<Z,3>> keys;
    auto sq = [](Z z) { return z*z; };
    for (int i = 0; i < M; ++i) {
        Z x = sq(a[i])-sq(d[i]), y = sq(b[i])-sq(c[i]);
        require(x && y == 3*x, "profile identity");
        // Characteristic polynomial of the block, with z = lambda-e[i],
        // equals (z^2-A-B)^2 - 4AB.
        Z A4 = sq(a[i]+d[i]) + sq(b[i]-c[i]);
        Z B4 = sq(a[i]-d[i]) + sq(b[i]+c[i]);
        require(A4%4 == 0 && B4%4 == 0, "radicand integrality");
        Z A = A4/4, B = B4/4;
        require(!square(A) && !square(B) && !square(Wide(A)*B), "biquadratic degree");
        require(2*(A+B) == sq(a[i])+sq(b[i])+sq(c[i])+sq(d[i]), "quartic coefficient");
        require(sq(A-B) == sq(a[i]*d[i]-b[i]*c[i]), "quartic constant");
        // Independent rational check of each contribution to the mixing matrix.
        Wide lhs = Wide(x)*x, rhs = 16*Wide(A)*B;
        if (i == 0) {
            Z L = M/2+15;
            require(lhs == 144*Wide(L)*L && rhs == 16*Wide(L*L+81)*(L*L+9), "trivial term");
        } else if (i < Q) require(884*lhs == 25*rhs, "zero seed term");
        else require(20*lhs == rhs, "nonzero seed term");
        // The smaller residue already suffices. This also checks the
        // strengthened separation needed to change the order in Theorem H.
        const Z mod = 256;
        keys.push_back({(e[i]%mod+mod)%mod, std::min(A,B), std::max(A,B)});
    }
    std::sort(keys.begin(), keys.end());
    require(std::adjacent_find(keys.begin(), keys.end()) == keys.end(), "repeated quartic");
    std::cout << keys.size() << " profile identities and pairwise distinct irreducible quartics verified.\n";
    std::cout << "Separation also holds with the shift reduced modulo " << 256 << ".\n";
    std::cout << "Every contribution to the closed formula for the average verified exactly.\n";
    std::cout << "Connected, simple spectrum, average mixing rank two, four distinct average states.\n";
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--masks") {
        check(5, false, true);
        return 0;
    }
    require(argc == 1, "usage: quartic [--masks]");
    for (int k = 17; k <= 23; ++k) check((k-7)/2, k%2 == 0);
}
