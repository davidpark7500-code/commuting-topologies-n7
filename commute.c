// commute.c -- exact counts of commuting pairs of finite topologies.
//
//   t(n)  = number of ordered pairs of topologies on {1..n} whose interior
//           operators commute                      (OEIS A399775)
//   c(n)  = same for topologies on subsets of {1..n} (OEIS A399085)
//   p(n)  = same as t(n) but both topologies T0 (i.e. both partial orders)
//
// A topology on a finite set U is the same thing as a preorder (quasi-order)
// R on U; write N(x) = {y : x R y} for the smallest open set containing x.
// Its interior operator on subsets S of {1..n} is
//        A(S) = { x in U_A : N_A(x) subset of S }.
// Then  A(B(S)) = { x in D_AB : M_AB(x) subset of S }  with
//        D_AB    = { x in U_A : N_A(x) subset of U_B },
//        M_AB(x) = union of N_B(y) over y in N_A(x).
// So A and B commute  iff  D_AB = D_BA and M_AB = M_BA on that set.
// For U_A = U_B = {1..n} this is the relational identity R_A o R_B = R_B o R_A.
//
// Method: simultaneous relabelling preserves commutation, so test one
// representative A per isomorphism class against every B, weighted by the
// size of the class.
//
// Build:  gcc -O3 -march=native -fopenmp -o commute commute.c
// Run:    ./commute N            (N <= 7)

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef uint64_t u64;
#define MAXN 7

static u64 *P[MAXN + 1];       // P[k] = all preorders on {0..k-1}; byte x = N(x)
static size_t cnt[MAXN + 1];
static u64 *rep[MAXN + 1];     // one representative per isomorphism class
static u64 *orb[MAXN + 1];     // size of that class (labelled preorders on [k])
static size_t ncls[MAXN + 1];

static int cmp_u64(const void *a, const void *b) {
    u64 x = *(const u64 *)a, y = *(const u64 *)b;
    return x < y ? -1 : x > y;
}

// ---- all preorders on [k], built by adding the point z = k-1 to each
//      preorder on [k-1]: choose D = {y : y <= z} (a down-set) and
//      U = {y : z <= y} (an up-set) with every d in D below every u in U.
static void gen(int k) {
    if (k == 0) { P[0] = malloc(8); P[0][0] = 0; cnt[0] = 1; return; }
    int m = k - 1, z = k - 1;
    size_t cap = 1024, c = 0;
    u64 *out = malloc(cap * 8);
    for (size_t i = 0; i < cnt[m]; i++) {
        u64 R = P[m][i];
        unsigned up[MAXN], dn[MAXN];
        for (int x = 0; x < m; x++) { up[x] = (R >> (8 * x)) & 0xff; dn[x] = 0; }
        for (int x = 0; x < m; x++)
            for (int y = 0; y < m; y++)
                if (up[x] >> y & 1) dn[y] |= 1u << x;
        unsigned full = (1u << m) - 1;
        for (unsigned D = 0; D <= full; D++) {
            unsigned cl = 0, common = full; int ok = 1;
            for (int d = 0; d < m; d++) if (D >> d & 1) { cl |= dn[d]; common &= up[d]; }
            if (cl & ~D) ok = 0;
            if (!ok) continue;
            for (unsigned U = 0; U <= full; U++) {
                if (U & ~common) continue;
                unsigned cu = 0;
                for (int u = 0; u < m; u++) if (U >> u & 1) cu |= up[u];
                if (cu & ~U) continue;
                u64 S = 0;
                for (int x = 0; x < m; x++)
                    S |= (u64)(up[x] | ((D >> x & 1) << z)) << (8 * x);
                S |= (u64)(U | (1u << z)) << (8 * z);
                if (c == cap) { cap *= 2; out = realloc(out, cap * 8); }
                out[c++] = S;
            }
        }
    }
    qsort(out, c, 8, cmp_u64);
    for (size_t i = 1; i < c; i++)
        if (out[i] == out[i - 1]) { fprintf(stderr, "duplicate preorder\n"); exit(1); }
    P[k] = out; cnt[k] = c;
}

// ---- isomorphism classes of preorders on [k] by orbit marking
static void classes(int k) {
    int perm[5040][MAXN]; int np = 0;
    int a[MAXN]; for (int i = 0; i < k; i++) a[i] = i;
    // all permutations of k points (lexicographic next-permutation)
    for (;;) {
        memcpy(perm[np++], a, sizeof(int) * (k ? k : 1));
        int i = k - 2; while (i >= 0 && a[i] > a[i + 1]) i--;
        if (i < 0) break;
        int j = k - 1; while (a[j] < a[i]) j--;
        int t = a[i]; a[i] = a[j]; a[j] = t;
        for (int l = i + 1, r = k - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    }
    unsigned char *seen = calloc(cnt[k], 1);
    size_t cap = 64, c = 0;
    rep[k] = malloc(cap * 8); orb[k] = malloc(cap * 8);
    for (size_t i = 0; i < cnt[k]; i++) {
        if (seen[i]) continue;
        u64 R = P[k][i], sz = 0;
        for (int q = 0; q < np; q++) {
            u64 S = 0;
            for (int x = 0; x < k; x++) {
                unsigned row = (R >> (8 * x)) & 0xff, nr = 0;
                for (int y = 0; y < k; y++) if (row >> y & 1) nr |= 1u << perm[q][y];
                S |= (u64)nr << (8 * perm[q][x]);
            }
            u64 *f = bsearch(&S, P[k], cnt[k], 8, cmp_u64);
            if (!f) { fprintf(stderr, "image not found\n"); exit(1); }
            size_t j = f - P[k];
            if (!seen[j]) { seen[j] = 1; sz++; }
        }
        if (c == cap) { cap *= 2; rep[k] = realloc(rep[k], cap * 8); orb[k] = realloc(orb[k], cap * 8); }
        rep[k][c] = R; orb[k][c] = sz; c++;
    }
    ncls[k] = c; free(seen);
}

static int is_poset(u64 R, int k) {     // antisymmetric?
    for (int x = 0; x < k; x++)
        for (int y = x + 1; y < k; y++)
            if (((R >> (8 * x)) >> y & 1) && ((R >> (8 * y)) >> x & 1)) return 0;
    return 1;
}

static u64 binom(int n, int k) { u64 r = 1; for (int i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; }

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 6;
    if (n < 1 || n > MAXN) { fprintf(stderr, "n must be 1..7\n"); return 1; }
    for (int k = 0; k <= n; k++) { gen(k); classes(k); }
    fprintf(stderr, "n=%d  preorders on [k], k=0..n:", n);
    for (int k = 0; k <= n; k++) fprintf(stderr, " %zu", cnt[k]);
    fprintf(stderr, "\n      isomorphism classes:      ");
    for (int k = 0; k <= n; k++) fprintf(stderr, " %zu", ncls[k]);
    fprintf(stderr, "\n");

    // ---- list of all B: preorders on every subset E of [n], packed as
    //      byte x = N(x) (0 if x not in E), byte 7 = E.
    //      Order: proper subsets, then full non-posets, then full posets.
    size_t nB = 0;
    for (int k = 0; k <= n; k++) nB += binom(n, k) * cnt[k];
    u64 *B = malloc(nB * 8);
    size_t pos = 0;
    unsigned fullmask = (1u << n) - 1;
    for (unsigned E = 0; E < fullmask; E++) {
        int k = __builtin_popcount(E), el[MAXN], m = 0;
        for (int x = 0; x < n; x++) if (E >> x & 1) el[m++] = x;
        for (size_t i = 0; i < cnt[k]; i++) {
            u64 R = P[k][i], S = (u64)E << 56;
            for (int x = 0; x < k; x++) {
                unsigned row = (R >> (8 * x)) & 0xff, nr = 0;
                for (int y = 0; y < k; y++) if (row >> y & 1) nr |= 1u << el[y];
                S |= (u64)nr << (8 * el[x]);
            }
            B[pos++] = S;
        }
    }
    size_t startFull = pos;
    for (size_t i = 0; i < cnt[n]; i++) if (!is_poset(P[n][i], n)) B[pos++] = P[n][i] | ((u64)fullmask << 56);
    size_t startPoset = pos;
    for (size_t i = 0; i < cnt[n]; i++) if (is_poset(P[n][i], n)) B[pos++] = P[n][i] | ((u64)fullmask << 56);
    if (pos != nB) { fprintf(stderr, "count mismatch\n"); return 1; }
    fprintf(stderr, "      operators (preorders on subsets): %zu, full: %zu, full posets: %zu\n",
            nB, nB - startFull, nB - startPoset);

    // ---- representatives A with weights
    size_t nA = 0; for (int k = 0; k <= n; k++) nA += ncls[k];
    u64 *A = malloc(nA * 8), *W = malloc(nA * 8); int *AK = malloc(nA * sizeof(int));
    size_t ia = 0; u64 wsum = 0;
    for (int k = 0; k <= n; k++)
        for (size_t i = 0; i < ncls[k]; i++) {
            A[ia] = rep[k][i] | ((u64)((1u << k) - 1) << 56);   // lives on {0..k-1}
            W[ia] = orb[k][i] * binom(n, k); AK[ia] = k; wsum += W[ia]; ia++;
        }
    if (wsum != nB) { fprintf(stderr, "weight mismatch\n"); return 1; }

    u64 tot_c = 0, tot_t = 0, tot_p = 0; size_t done = 0;
    double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:tot_c, tot_t, tot_p)
    for (size_t ai = 0; ai < nA; ai++) {
        u64 a = A[ai];
        unsigned UA = a >> 56, rA[MAXN], TA[128];
        u64 sel[MAXN];
        for (int x = 0; x < n; x++) {
            rA[x] = (a >> (8 * x)) & 0x7f; sel[x] = 0;
            for (int y = 0; y < n; y++) if (rA[x] >> y & 1) sel[x] |= (u64)0x7f << (8 * y);
        }
        for (unsigned mk = 0; mk < 128; mk++) {
            unsigned v = 0;
            for (int y = 0; y < n; y++) if (mk >> y & 1) v |= rA[y];
            TA[mk] = v;
        }
        u64 c1 = 0, c2 = 0, c3 = 0;
        for (size_t bi = 0; bi < nB; bi++) {
            u64 b = B[bi];
            unsigned UB = b >> 56;
            int ok = 1;
            for (int x = 0; x < n; x++) {
                unsigned rb = (b >> (8 * x)) & 0x7f;
                int inAB = (UA >> x & 1) && !(rA[x] & ~UB);
                int inBA = (UB >> x & 1) && !(rb & ~UA);
                if (inAB != inBA) { ok = 0; break; }
                if (inAB) {
                    u64 v = b & sel[x];
                    v |= v >> 32; v |= v >> 16; v |= v >> 8;
                    if ((unsigned)(v & 0x7f) != TA[rb]) { ok = 0; break; }
                }
            }
            if (ok) { if (bi < startFull) c1++; else if (bi < startPoset) c2++; else c3++; }
        }
        tot_c += W[ai] * (c1 + c2 + c3);
        if (AK[ai] == n) {
            tot_t += W[ai] * (c2 + c3);
            if (is_poset(a & 0x00ffffffffffffffULL, n)) tot_p += W[ai] * c3;
        }
        #pragma omp critical
        {
            done++;
            if (done % 200 == 0 || done == nA)
                fprintf(stderr, "  %zu/%zu reps, %.0f s\n", done, nA, omp_get_wtime() - t0);
        }
    }
    printf("n=%d  T=%zu  io=%zu  t=%llu  c=%llu  p=%llu\n", n, cnt[n], nB,
           (unsigned long long)tot_t, (unsigned long long)tot_c, (unsigned long long)tot_p);
    return 0;
}
