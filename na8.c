// na8.c -- independent exact count, for ONE given preorder A on 8 points, of the preorders B on 8 points
// with A o B = B o A. Shares no code with commute8.c. B runs over everything: every preorder on 7 points
// (brute-force list, as in mc8.c) extended by a new point with D = points below it, U = points above it,
// where validity of (D, U) is tested by checking transitivity of the resulting relation directly, after a
// cheap necessary pre-test (D closed downwards, U closed upwards).
// Build: gcc -O3 -march=native -fopenmp -o na8 na8.c     Run: ./na8 HEX_A [HEX_A ...]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static inline unsigned row(u64 R, int x) { return (R >> (8 * x)) & 0xff; }
static int transitive(u64 R, int n) { for (int x = 0; x < n; x++) { unsigned r = row(R, x); for (int y = 0; y < n; y++) if ((r >> y & 1) && (row(R, y) & ~r)) return 0; } return 1; }
static inline u64 add_point(u64 R, int m, unsigned D, unsigned U) { for (int x = 0; x < m; x++) if (D >> x & 1) R |= (u64)1 << (8 * x + m); return R | ((u64)(U | (1u << m)) << (8 * m)); }
static u64 compose(u64 R, u64 S, int n) { u64 C = 0; for (int x = 0; x < n; x++) { unsigned r = row(R, x), c = 0; for (int y = 0; y < n; y++) if (r >> y & 1) c |= row(S, y); C |= (u64)c << (8 * x); } return C; }
int main(int argc, char **argv) {
    int n = 8; size_t cnt = 1; u64 *L = malloc(8); L[0] = 1;
    for (int m = 1; m < n - 1; m++) {
        size_t c2 = 0, cap2 = 1024; u64 *L2 = malloc(cap2 * 8);
        for (size_t i = 0; i < cnt; i++) for (unsigned D = 0; D < (1u << m); D++) for (unsigned U = 0; U < (1u << m); U++) {
            u64 R = add_point(L[i], m, D, U);
            if (transitive(R, m + 1)) { if (c2 == cap2) { cap2 *= 2; L2 = realloc(L2, cap2 * 8); } L2[c2++] = R; }
        }
        free(L); L = L2; cnt = c2;
    }
    int nA = argc - 1; u64 A[16], N[16] = {0}, total = 0;
    for (int i = 0; i < nA; i++) { A[i] = strtoull(argv[i + 1], NULL, 16); if (!transitive(A[i], n)) { fprintf(stderr, "A[%d] is not a preorder\n", i); return 1; } }
    #pragma omp parallel
    {
        u64 lN[16] = {0}, lt = 0;
        #pragma omp for schedule(dynamic, 4096)
        for (size_t i = 0; i < cnt; i++) {
            u64 R = L[i]; unsigned dl[128], ul[128]; int nd = 0, nu = 0;
            for (unsigned S = 0; S < 128; S++) {
                int dok = 1, uok = 1;
                for (int x = 0; x < 7; x++) for (int y = 0; y < 7; y++) if (row(R, x) >> y & 1) {   // x <= y
                    if ((S >> y & 1) && !(S >> x & 1)) dok = 0;      // y in D needs x in D
                    if ((S >> x & 1) && !(S >> y & 1)) uok = 0;      // x in U needs y in U
                }
                if (dok) dl[nd++] = S; if (uok) ul[nu++] = S;
            }
            for (int a = 0; a < nd; a++) for (int b = 0; b < nu; b++) {
                u64 B = add_point(R, 7, dl[a], ul[b]);
                if (!transitive(B, 8)) continue;
                lt++;
                for (int k = 0; k < nA; k++) lN[k] += compose(A[k], B, 8) == compose(B, A[k], 8);
            }
        }
        #pragma omp critical
        { total += lt; for (int k = 0; k < nA; k++) N[k] += lN[k]; }
    }
    printf("preorders on 8 points enumerated: %llu (known 642779354)\n", (unsigned long long)total);
    for (int k = 0; k < nA; k++) printf("A=%016llx  N(A)=%llu\n", (unsigned long long)A[k], (unsigned long long)N[k]);
    return 0;
}
