// Necessary condition for rank two. Input: headerless graph6 from geng -c.
// clang++ or g++ -std=c++17 -O3 screen.cpp -o screen
// Each column diag(A^h) is a linear functional of the average states.
// At rank two their differences from vertex 0 must all be proportional.
// Keep the zero-dimensional case too (in particular, the four-cycle).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>

namespace {
constexpr int limit = 11;
using Integer = std::int64_t;
using Row = Integer[limit];
using Matrix = Row[limit];

// With n <= 11 and h <= 10, every count is at most 10^10. Products of
// two differences can exceed int64, so compare in signed 128-bit arithmetic.
class Line {
    int pivot = -1;
    Row direction{};
public:
    bool accepts(int n, const Row &v) {
        if (pivot < 0) {
            for (int i = 1; i < n; ++i) {
                if (v[i] == v[0]) continue;
                pivot = i;
                for (int j = 0; j < n; ++j) direction[j] = v[j] - v[0];
                break;
            }
            return true;
        }
        for (int i = 1; i < n; ++i) {
            if (__int128(direction[pivot]) * (v[i] - v[0]) !=
                __int128(direction[i]) * (v[pivot] - v[0])) return false;
        }
        return true;
    }
};

bool keep(int n, const char *data) {
    if (n <= 3) return true; // Only I, A and possibly A^2.
    unsigned neighbors[limit]{};
    for (int j = 1, k = 0; j < n; ++j) {
        for (int i = 0; i < j; ++i, ++k) {
            if (((data[k/6] - 63) >> (5 - k%6)) & 1) {
                neighbors[i] |= 1u << j;
                neighbors[j] |= 1u << i;
            }
        }
    }
    Line line;
    Row v{};
    for (int i = 0; i < n; ++i) v[i] = __builtin_popcount(neighbors[i]);
    line.accepts(n, v); // Degrees, h = 2.
    for (int i = 0; i < n; ++i) {
        v[i] = 0;
        for (unsigned m = neighbors[i]; m; m &= m - 1)
            v[i] += __builtin_popcount(neighbors[i] & neighbors[__builtin_ctz(m)]);
    }
    if (!line.accepts(n, v)) return false; // h = 3.
    if (n == 4) return true;

    Matrix first, second;
    Row *power = first, *next = second;
    for (int i = 0; i < n; ++i) {
        v[i] = 0;
        for (int j = 0; j < n; ++j) {
            power[i][j] = __builtin_popcount(neighbors[i] & neighbors[j]);
            v[i] += power[i][j] * power[i][j];
        }
    }
    if (!line.accepts(n, v)) return false; // h = 4.
    for (int h = 5; h < n; h += 2) {
        // For h = 2t+1 use A^t and A^(t+1). Symmetry turns the diagonal
        // of their product into row dot products. Reuse A^(t+1) for h+1.
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j <= i; ++j) {
                Integer total = 0;
                for (unsigned m = neighbors[i]; m; m &= m - 1)
                    total += power[j][__builtin_ctz(m)];
                next[i][j] = next[j][i] = total;
            }
        }
        for (int i = 0; i < n; ++i) {
            v[i] = 0;
            for (int j = 0; j < n; ++j) v[i] += next[i][j] * power[i][j];
        }
        if (!line.accepts(n, v)) return false;
        if (h+1 == n) break;
        for (int i = 0; i < n; ++i) {
            v[i] = 0;
            for (int j = 0; j < n; ++j) v[i] += next[i][j] * next[i][j];
        }
        if (!line.accepts(n, v)) return false;
        std::swap(power, next);
    }
    return true;
}
} // namespace

int main() {
    char buf[64];
    long long seen = 0, kept = 0;
    while (std::fgets(buf, sizeof buf, stdin)) {
        int n = buf[0] - 63, bytes = (n*(n-1)/2+5)/6;
        if (n < 1 || n > limit || std::strlen(buf) != size_t(bytes+2) ||
            buf[bytes+1] != '\n' ||
            !std::all_of(buf+1, buf+1+bytes, [](char x) { return x >= 63 && x <= 126; })) {
            std::fputs("Expected one headerless graph6 record of order 1..11 per line.\n", stderr);
            return 1;
        }
        ++seen;
        if (keep(n, buf+1)) {
            if (std::fputs(buf, stdout) == EOF) return 1;
            ++kept;
        }
    }
    if (std::ferror(stdin) || std::fflush(stdout) != 0) return 1;
    std::fprintf(stderr, "%lld %lld\n", seen, kept);
}
