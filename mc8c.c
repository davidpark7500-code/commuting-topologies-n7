// mc8c.c -- independent Monte Carlo sanity check of c(n): pairs of topologies on SUBSETS of {1..n}.
//
// Shares no code with commute8.c. Works straight from the definition in OEIS A399085:
//   * an operator is a topology on a subset E; its interior operator on the power set of {1..n} is
//     A(S) = { x in E : N(x) inside S };
//   * A and B commute when A(B(S)) = B(A(S)) for all 2^n subsets S (all 256 are tested).
// A uniformly random operator: choose the size k of E with probability C(n,k) T(k) / total, a uniform
// k-subset, and a uniform preorder on k points (k < n from a brute-force list; k = n by rejection, as in mc8.c).
// Also reports the estimate restricted to pairs where both live on all n points, i.e. t(n) again.
//
// Build: gcc -O3 -march=native -o mc8c mc8c.c -lm      Run: ./mc8c N PAIRS [seed]

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
static const double T_known[9] = {1, 1, 4, 29, 355, 6942, 209527, 9535241, 642779354.0};

static u64 rng_s;
static inline u64 rng(void) { u64 z = (rng_s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static inline unsigned row(u64 R, int x) { return (R >> (8 * x)) & 0xff; }
static int transitive(u64 R, int n) { for (int x = 0; x < n; x++) { unsigned r = row(R, x); for (int y = 0; y < n; y++) if ((r >> y & 1) && (row(R, y) & ~r)) return 0; } return 1; }
static inline u64 add_point(u64 R, int m, unsigned D, unsigned U) { for (int x = 0; x < m; x++) if (D >> x & 1) R |= (u64)1 << (8 * x + m); return R | ((u64)(U | (1u << m)) << (8 * m)); }

typedef struct { unsigned E; unsigned nb[8]; } Op;       // domain and neighbourhoods (as subsets of {0..n-1})
static inline unsigned interior(const Op *a, unsigned S, int n) { unsigned r = 0; for (int x = 0; x < n; x++) if ((a->E >> x & 1) && !(a->nb[x] & ~S)) r |= 1u << x; return r; }

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 8; long pairs = argc > 2 ? atol(argv[2]) : 1000000;
    rng_s = 0xD1B54A32D192ED03ULL * (argc > 3 ? (u64)atol(argv[3]) : 1);
    u64 *L[9]; size_t cnt[9];
    L[0] = malloc(8); L[0][0] = 0; cnt[0] = 1; L[1] = malloc(8); L[1][0] = 1; cnt[1] = 1;
    for (int m = 1; m < n - 1; m++) {                      // preorders on m+1 points from those on m points, brute force
        size_t c2 = 0, cap2 = 1024; u64 *L2 = malloc(cap2 * 8);
        for (size_t i = 0; i < cnt[m]; i++) for (unsigned D = 0; D < (1u << m); D++) for (unsigned U = 0; U < (1u << m); U++) {
            u64 R = add_point(L[m][i], m, D, U);
            if (transitive(R, m + 1)) { if (c2 == cap2) { cap2 *= 2; L2 = realloc(L2, cap2 * 8); } L2[c2++] = R; }
        }
        L[m + 1] = L2; cnt[m + 1] = c2;
        if ((double)c2 != T_known[m + 1]) { fprintf(stderr, "count mismatch at %d points\n", m + 1); return 1; }
    }
    double w[9], tot = 0, binom = 1;
    for (int k = 0; k <= n; k++) { w[k] = binom * T_known[k]; tot += w[k]; binom = binom * (n - k) / (k + 1); }
    long comm = 0, bothfull = 0, bothfullcomm = 0, kcount[9] = {0};
    for (long it = 0; it < pairs; it++) {
        Op op[2];
        for (int j = 0; j < 2; j++) {
            double u = (rng() >> 11) * (1.0 / 9007199254740992.0) * tot; int k = 0;
            while (k < n && u >= w[k]) { u -= w[k]; k++; }
            kcount[k]++;
            unsigned E = 0; int el[8], m = 0;               // uniform k-subset by partial shuffle
            int idx[8]; for (int i = 0; i < n; i++) idx[i] = i;
            for (int i = 0; i < k; i++) { int q = i + (int)(rng() % (u64)(n - i)); int t = idx[i]; idx[i] = idx[q]; idx[q] = t; E |= 1u << idx[i]; }
            for (int x = 0; x < n; x++) if (E >> x & 1) el[m++] = x;
            u64 R;
            if (k < n || n == 1) R = L[k][rng() % cnt[k]];
            else for (;;) { u64 r = rng(); R = add_point(L[n - 1][(r >> 20) % cnt[n - 1]], n - 1, (unsigned)r & ((1u << (n - 1)) - 1), (unsigned)(r >> 8) & ((1u << (n - 1)) - 1)); if (transitive(R, n)) break; }
            op[j].E = E; for (int x = 0; x < 8; x++) op[j].nb[x] = 0;
            for (int i = 0; i < k; i++) { unsigned r = row(R, i), v = 0; for (int y = 0; y < k; y++) if (r >> y & 1) v |= 1u << el[y]; op[j].nb[el[i]] = v; }
        }
        int c = 1;
        for (unsigned S = 0; S < (1u << n) && c; S++) c = interior(&op[0], interior(&op[1], S, n), n) == interior(&op[1], interior(&op[0], S, n), n);
        comm += c;
        if (op[0].E == (1u << n) - 1 && op[1].E == (1u << n) - 1) { bothfull++; bothfullcomm += c; }
    }
    double f = (double)comm / pairs, se = sqrt(f * (1 - f) / pairs), g = (double)bothfullcomm / bothfull, sg = sqrt(g * (1 - g) / bothfull), Tn = T_known[n];
    printf("n=%d pairs=%ld  operators in total %.0f; share drawn on all n points %.4f (expected %.4f)\n", n, pairs, tot, (double)kcount[n] / (2.0 * pairs), w[n] / tot);
    printf("  all operators:  fraction commuting = %.6f +- %.6f   =>  c(%d) ~ %.4e +- %.2e\n", f, se, n, f * tot * tot, se * tot * tot);
    printf("  both on all n points: fraction commuting = %.6f +- %.6f   =>  t(%d) ~ %.4e +- %.2e\n", g, sg, n, g * Tn * Tn, sg * Tn * Tn);
    return 0;
}
