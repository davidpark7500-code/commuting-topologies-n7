// commute8.c -- commuting pairs of finite topologies for n up to 8.
//
//   t(n) = ordered pairs of topologies on {1..n} with commuting interior operators (OEIS A399775)
//   c(n) = the same for topologies on subsets of {1..n}                              (OEIS A399085)
//   p(n) = as t(n), both topologies T0 (ordered pairs of commuting partial orders)
//
// A topology on a finite set is a preorder; byte x of a 64-bit word holds N(x) = {y : x <= y}.
// Two full preorders A, B commute when  U_{y in N_A(x)} N_B(y) = U_{y in N_B(x)} N_A(y)  for every x.
// As in commute.c, A runs over one representative per isomorphism class (weighted by class size)
// and B over every labelled preorder.
//
// What is new compared with commute.c, so that n = 8 is reachable on a small machine:
//
//  (1) The preorders on n points are never stored. Each is a one-point extension (D, U) of a
//      preorder B' on n-1 points: D = points below the new point z, U = points above it.
//
//  (2) SHORTCUT. Fix A and B'. Write Y = old points below z in A, az = old points above z in A,
//      a'_x = N_A(x) minus z,  t_x = U_{y in N_B'(x)} a'_y,  s_x = U_{y in a'_x} N_B'(y).
//      Splitting the commuting condition at each point into its old-point part and its z-coordinate
//      shows that the extension (D, U) of B' commutes with A exactly when
//         (i)   x not in Y:  s_x = t_x  and (x not in D, or az inside t_x);   or  s_x = t_x u az  and  x in D
//         (ii)  x in Y:      s_x inside t_x,  and  t_x minus s_x  inside U inside t_x
//         (iii) x not in Y:  (some point of D is A-above x)  <=>  (x in D, or some point of Y is B'-above x)
//         (iv)  at z:        A-up(U) u az  =  B'-up(az) u U          (old-point parts)
//      (i), (iii) involve only D; (ii), (iv) only U. So for each pair (A, B'): most die at the first x
//      in (i)/(ii); otherwise list the admissible down-sets D and up-sets U and count the pairs (D, U)
//      that form an extension (every point of D below every point of U).
//      Mode 2 does the same sums by the plain test on every extension, for cross-checking, and
//      VERIFY=1 re-tests every counted pair with the plain test.
//
//  (3) c(n) = t(n) + 2 X + PP, where X = pairs (A on a proper subset, B on all points) and
//      PP = pairs with both on proper subsets. PP is counted directly. For X: if A lives on a subset E
//      and B on everything, they commute exactly when E is up-closed in B and A commutes with B
//      restricted to E. Hence
//         X = sum_k C(n,k) * sum over commuting full pairs (A, B1) on k points of e(B1, n-k),
//      e(B1, m) = number of preorders on k+m points in which the first k points are up-closed and
//      carry B1. Mode 16 counts X directly instead, for cross-checking.
//
// Build:  gcc -O3 -march=native -fopenmp -o commute8 commute8.c     (clang: -Xclang -fopenmp -lomp)
// Run:    ./commute8 N [M r] [mode]
//         mode bits: 1 = t,p by the shortcut   2 = t,p by the plain test   4 = PP   8 = X by formula
//                    16 = X by direct count.   Default 13 (= 1+4+8: everything, fast).
//         M r: do only the work items with index = r mod M; partial sums from all r add up.

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef uint64_t u64;
typedef uint8_t u8;
#define MAXN 8
#define EXTMAX 16384
#define ECAP 4096
#ifndef NBP
#define NBP 256
#endif

static const u64 T_known[9] = {1, 1, 4, 29, 355, 6942, 209527, 9535241, 642779354ULL};   // OEIS A000798
static const u64 C_known[9] = {1, 1, 3, 9, 33, 139, 718, 4535, 35979};                    // OEIS A001930

static u64 *P[MAXN]; static size_t cnt[MAXN];           // all preorders on [k], k <= n-1
static u64 *rep[MAXN], *orb[MAXN]; static size_t ncls[MAXN];

static int cmp_u64(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? -1 : x > y; }
static u64 binom(int n, int k) { u64 r = 1; for (int i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; }
static int is_poset(u64 R, int k) {
    for (int x = 0; x < k; x++) for (int y = x + 1; y < k; y++)
        if (((R >> (8 * x)) >> y & 1) && ((R >> (8 * y)) >> x & 1)) return 0;
    return 1;
}

// all one-point extensions of the preorder R on [m]; new point z = m.
// D = points below z (a down-set), U = points above z (an up-set), every d in D below every u in U.
// forbidD: points that must not lie below z.
static inline int extend(u64 R, int m, int Rposet, unsigned forbidD, u64 *out, u8 *pos, u8 *Do, u8 *Uo) {
    unsigned up[MAXN], dn[MAXN], full = (1u << m) - 1, ups[256]; int nu = 0, c = 0;
    for (int x = 0; x < m; x++) { up[x] = (R >> (8 * x)) & 0xff; dn[x] = 0; }
    for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) if (up[x] >> y & 1) dn[y] |= 1u << x;
    for (unsigned U = 0; U <= full; U++) { unsigned cu = 0; for (int u = 0; u < m; u++) if (U >> u & 1) cu |= up[u]; if (!(cu & ~U)) ups[nu++] = U; }
    for (unsigned D = 0; D <= full; D++) {
        if (D & forbidD) continue;
        unsigned cl = 0, common = full;
        for (int d = 0; d < m; d++) if (D >> d & 1) { cl |= dn[d]; common &= up[d]; }
        if (cl & ~D) continue;
        u64 base = 0;
        for (int x = 0; x < m; x++) base |= (u64)(up[x] | ((D >> x & 1) << m)) << (8 * x);
        for (int i = 0; i < nu; i++) {
            unsigned U = ups[i]; if (U & ~common) continue;
            out[c] = base | ((u64)(U | (1u << m)) << (8 * m));
            if (pos) pos[c] = Rposet && !(D & U);
            if (Do) { Do[c] = D; Uo[c] = U; }
            c++;
        }
    }
    return c;
}

// down-sets D of R (each with cD = points above every point of D) and up-sets U of R
static inline void dulist(u64 R, int m, u8 *Dl, u8 *cD, int *nD, u8 *Ul, int *nU) {
    unsigned up[MAXN], dn[MAXN], full = (1u << m) - 1; int a = 0, b = 0;
    for (int x = 0; x < m; x++) { up[x] = (R >> (8 * x)) & 0xff; dn[x] = 0; }
    for (int x = 0; x < m; x++) for (int y = 0; y < m; y++) if (up[x] >> y & 1) dn[y] |= 1u << x;
    for (unsigned S = 0; S <= full; S++) {
        unsigned cu = 0, cl = 0, common = full;
        for (int u = 0; u < m; u++) if (S >> u & 1) { cu |= up[u]; cl |= dn[u]; common &= up[u]; }
        if (!(cu & ~S)) Ul[b++] = S;
        if (!(cl & ~S)) { Dl[a] = S; cD[a++] = common; }
    }
    *nD = a; *nU = b;
}

static void gen(int k) {
    if (k == 0) { P[0] = malloc(8); P[0][0] = 0; cnt[0] = 1; return; }
    size_t cap = 1024, c = 0; u64 *out = malloc(cap * 8); u64 *buf = malloc(EXTMAX * 8);
    for (size_t i = 0; i < cnt[k - 1]; i++) {
        int m = extend(P[k - 1][i], k - 1, 0, 0, buf, NULL, NULL, NULL);
        if (c + m > cap) { while (c + m > cap) cap *= 2; out = realloc(out, cap * 8); }
        memcpy(out + c, buf, 8 * (size_t)m); c += m;
    }
    free(buf);
    qsort(out, c, 8, cmp_u64);
    for (size_t i = 1; i < c; i++) if (out[i] == out[i - 1]) { fprintf(stderr, "duplicate preorder\n"); exit(1); }
    if (c != T_known[k]) { fprintf(stderr, "wrong number of preorders on %d points\n", k); exit(1); }
    P[k] = out; cnt[k] = c;
}

static int nperm; static u8 (*permv)[MAXN]; static u8 (*permbits)[256];
static void build_perms(int k) {
    nperm = 1; for (int i = 2; i <= k; i++) nperm *= i;
    permv = malloc((size_t)nperm * MAXN); permbits = malloc((size_t)nperm * 256);
    int a[MAXN]; for (int i = 0; i < k; i++) a[i] = i;
    for (int q = 0;; q++) {
        for (int i = 0; i < k; i++) permv[q][i] = a[i];
        for (unsigned mk = 0; mk < 256; mk++) { unsigned v = 0; for (int y = 0; y < k; y++) if (mk >> y & 1) v |= 1u << a[y]; permbits[q][mk] = v; }
        int i = k - 2; while (i >= 0 && a[i] > a[i + 1]) i--;
        if (i < 0) break;
        int j = k - 1; while (a[j] < a[i]) j--;
        int t = a[i]; a[i] = a[j]; a[j] = t;
        for (int l = i + 1, r = k - 1; l < r; l++, r--) { t = a[l]; a[l] = a[r]; a[r] = t; }
    }
}
static inline u64 apply_perm(u64 R, int q, int k) {
    u64 S = 0;
    for (int x = 0; x < k; x++) S |= (u64)permbits[q][(R >> (8 * x)) & 0xff] << (8 * permv[q][x]);
    return S;
}

// isomorphism classes on [k] by orbit marking over the stored list (k <= n-1)
static void classes(int k) {
    build_perms(k);
    unsigned char *seen = calloc(cnt[k], 1);
    size_t cap = 64, c = 0; rep[k] = malloc(cap * 8); orb[k] = malloc(cap * 8);
    for (size_t i = 0; i < cnt[k]; i++) {
        if (seen[i]) continue;
        u64 R = P[k][i], sz = 0;
        for (int q = 0; q < nperm; q++) {
            u64 S = apply_perm(R, q, k);
            u64 *f = bsearch(&S, P[k], cnt[k], 8, cmp_u64);
            if (!f) { fprintf(stderr, "image not found\n"); exit(1); }
            size_t j = f - P[k]; if (!seen[j]) { seen[j] = 1; sz++; }
        }
        if (c == cap) { cap *= 2; rep[k] = realloc(rep[k], cap * 8); orb[k] = realloc(orb[k], cap * 8); }
        rep[k][c] = R; orb[k][c] = sz; c++;
    }
    if (c != C_known[k]) { fprintf(stderr, "wrong number of classes on %d points\n", k); exit(1); }
    ncls[k] = c; free(seen); free(permv); free(permbits);
}

// ---- a representative A with its lookup tables. npts = points of the ambient set, k = size of A's domain
typedef struct { u64 sel[MAXN]; u8 TA[256]; u8 rA[MAXN]; u8 UA, poset, Y, az; u8 dlo[16], dhi[16]; u64 W; } Rep;
static void make_rep(Rep *a, u64 R, int npts, int k, u64 W) {
    memset(a, 0, sizeof *a);
    a->UA = (1u << k) - 1; a->W = W; a->poset = (k == npts) && is_poset(R, npts);
    for (int x = 0; x < npts; x++) { a->rA[x] = (R >> (8 * x)) & 0xff; for (int y = 0; y < npts; y++) if (a->rA[x] >> y & 1) a->sel[x] |= (u64)0xff << (8 * y); }
    for (unsigned mk = 0; mk < 256; mk++) { unsigned v = 0; for (int y = 0; y < npts; y++) if (mk >> y & 1) v |= a->rA[y]; a->TA[mk] = v; }
    int z = npts - 1; unsigned M = (1u << z) - 1;
    for (int x = 0; x < z; x++) if (a->rA[x] >> z & 1) a->Y |= 1u << x;
    a->az = a->rA[z] & M;
    for (unsigned D = 0; D < 256; D++) { unsigned v = 0; for (int x = 0; x < npts; x++) if (a->rA[x] & D) v |= 1u << x; if (D < 16) a->dlo[D] = v; if (!(D & 15)) a->dhi[D >> 4] = v; }
}
// relabel R so that the last point has as few comparable points as possible (makes the shortcut sharper).
// The answer cannot depend on this choice; LASTPT=0..5 select different choices, used as a cross-check.
static u64 best_last(u64 R, int n, int strategy) {
    if (strategy == 0) return R;
    int z = n - 1, best = z, bc = 1 << 30;
    for (int q = 0; q < n; q++) {
        int below = 0, above = __builtin_popcount((unsigned)((R >> (8 * q)) & 0xff)) - 1;
        for (int x = 0; x < n; x++) if (x != q && ((R >> (8 * x)) >> q & 1)) below++;
        int cost = strategy == 1 ? 16 * (below + above) + below : strategy == 2 ? 16 * below + above : strategy == 3 ? 16 * above + below
                 : strategy == 4 ? -(16 * below + above) : -(16 * above + below);   // 4, 5: deliberately the opposite choice, for cross-checking
        if (cost < bc) { bc = cost; best = q; }
    }
    if (best == z) return R;
    u8 pm[MAXN]; for (int i = 0; i < n; i++) pm[i] = i; pm[best] = z; pm[z] = best;
    u64 S = 0;
    for (int x = 0; x < n; x++) { unsigned row = (R >> (8 * x)) & 0xff, v = 0; for (int y = 0; y < n; y++) if (row >> y & 1) v |= 1u << pm[y]; S |= (u64)v << (8 * pm[x]); }
    return S;
}

static inline int chk_full(u64 b, const Rep *a, int n) {
    for (int x = 0; x < n; x++) {
        u64 v = b & a->sel[x]; v |= v >> 32; v |= v >> 16; v |= v >> 8;
        if ((u8)v != a->TA[(b >> (8 * x)) & 0xff]) return 0;
    }
    return 1;
}
static inline int chk_gen(u64 b, unsigned UB, const Rep *a, int n) {
    unsigned UA = a->UA;
    for (int x = 0; x < n; x++) {
        unsigned rb = (b >> (8 * x)) & 0xff;
        int inAB = ((UA >> x) & 1) && !(a->rA[x] & ~UB);
        int inBA = ((UB >> x) & 1) && !(rb & ~UA);
        if (inAB != inBA) return 0;
        if (inAB) { u64 v = b & a->sel[x]; v |= v >> 32; v |= v >> 16; v |= v >> 8; if ((u8)v != a->TA[rb]) return 0; }
    }
    return 1;
}

// e(R, m): number of ways to add m points one at a time to R (on j points) with none of the points in
// `forbid` ever below a new point
static u64 ecnt(u64 R, int j, unsigned forbid, int m, u64 *arena) {
    if (m == 0) return 1;
    int c = extend(R, j, 0, forbid, arena, NULL, NULL, NULL);
    if (m == 1) return (u64)c;
    u64 s = 0;
    for (int i = 0; i < c; i++) s += ecnt(arena[i], j + 1, forbid, m - 1, arena + EXTMAX);
    return s;
}

// bit i of the result is set when lo is inside p[i] and p[i] is inside hi, for i < min(cnt, 32)
#ifdef __AVX2__
#include <immintrin.h>
static inline unsigned scan32(const u8 *p, int cnt, unsigned lo, unsigned hi) {
    __m256i v = _mm256_loadu_si256((const __m256i *)p);
    __m256i c = _mm256_or_si256(_mm256_andnot_si256(v, _mm256_set1_epi8((char)lo)), _mm256_andnot_si256(_mm256_set1_epi8((char)hi), v));
    unsigned m = (unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(c, _mm256_setzero_si256()));
    return cnt < 32 ? m & ((1u << cnt) - 1) : m;
}
#else
static inline unsigned scan32(const u8 *p, int cnt, unsigned lo, unsigned hi) {
    unsigned m = 0; if (cnt > 32) cnt = 32;
    for (int i = 0; i < cnt; i++) m |= (unsigned)(!((lo & ~p[i]) | (p[i] & ~hi) & 0xff)) << i;
    return m;
}
#endif

typedef struct { int type, k; unsigned E; size_t i0, i1; } Item;
typedef struct { u64 c; unsigned a; } CA;
static int cmp_ca(const void *x, const void *y) { u64 a = ((const CA *)x)->c, b = ((const CA *)y)->c; return a < b ? -1 : a > b; }

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 7;
    long M = argc > 3 ? atol(argv[2]) : 1, rr = argc > 3 ? atol(argv[3]) : 0;
    int mode = argc > 4 ? atoi(argv[4]) : (argc == 3 ? atoi(argv[2]) : 13);
    int strategy = getenv("LASTPT") ? atoi(getenv("LASTPT")) : 1;
    int verify = getenv("VERIFY") ? atoi(getenv("VERIFY")) : 0;
    if (n < 2 || n > MAXN || M < 1 || rr < 0 || rr >= M) { fprintf(stderr, "usage: commute8 N [M r] [mode], 2 <= N <= 8\n"); return 1; }
    double t0 = omp_get_wtime();
    for (int k = 0; k < n; k++) { gen(k); classes(k); }
    unsigned fullmask = (1u << n) - 1; int z = n - 1; unsigned Mold = (1u << z) - 1;

    // ---- full representatives on n points: extend the classes on n-1 points, reduce to canonical form
    Rep *Af = NULL; size_t nF = 0;
    if (mode & 3) {
        char fn[64]; snprintf(fn, sizeof fn, "reps_n%d.bin", n);
        CA *ca = NULL; size_t nc = 0; FILE *f = fopen(fn, "rb");
        if (f) { fseek(f, 0, SEEK_END); nc = ftell(f) / sizeof(CA); rewind(f); ca = malloc(nc * sizeof(CA)); if (fread(ca, sizeof(CA), nc, f) != nc) nc = 0; fclose(f); }
        build_perms(n);
        if (!nc) {
            size_t ccap = 1 << 16; u64 *cand = malloc(ccap * 8); u64 *buf = malloc(EXTMAX * 8);
            for (size_t i = 0; i < ncls[n - 1]; i++) {
                int m = extend(rep[n - 1][i], n - 1, 0, 0, buf, NULL, NULL, NULL);
                if (nc + m > ccap) { while (nc + m > ccap) ccap *= 2; cand = realloc(cand, ccap * 8); }
                memcpy(cand + nc, buf, 8 * (size_t)m); nc += m;
            }
            free(buf); ca = malloc(nc * sizeof(CA));
            #pragma omp parallel for schedule(dynamic, 64)
            for (size_t i = 0; i < nc; i++) {
                u64 best = ~0ULL; unsigned na = 0;
                for (int q = 0; q < nperm; q++) { u64 S = apply_perm(cand[i], q, n); if (S < best) { best = S; na = 1; } else if (S == best) na++; }
                ca[i].c = best; ca[i].a = na;
            }
            qsort(ca, nc, sizeof(CA), cmp_ca);
            size_t m = 0; for (size_t i = 0; i < nc; i++) if (i == 0 || ca[i].c != ca[i - 1].c) ca[m++] = ca[i];
            nc = m; free(cand);
            f = fopen(fn, "wb"); if (f) { fwrite(ca, sizeof(CA), nc, f); fclose(f); }
        }
        u64 labelled = 0; for (size_t i = 0; i < nc; i++) labelled += (u64)nperm / ca[i].a;
        fprintf(stderr, "n=%d: %zu classes, %llu labelled preorders (%.0f s)\n", n, nc, (unsigned long long)labelled, omp_get_wtime() - t0);
        if (nc != C_known[n] || labelled != T_known[n]) { fprintf(stderr, "class count or total does not match the known values\n"); return 1; }
        nF = nc; Af = calloc(nF, sizeof(Rep));
        for (size_t i = 0; i < nF; i++) make_rep(&Af[i], best_last(ca[i].c, n, strategy), n, n, (u64)nperm / ca[i].a);
        free(ca);
    }
    // ---- representatives on proper subsets
    Rep *Ap = NULL; size_t nP = 0;
    if (mode & 20) {
        for (int k = 0; k < n; k++) nP += ncls[k];
        Ap = calloc(nP, sizeof(Rep)); size_t ia = 0;
        for (int k = 0; k < n; k++) for (size_t i = 0; i < ncls[k]; i++) make_rep(&Ap[ia++], rep[k][i], n, k, orb[k][i] * binom(n, k));
    }

    // ---- work items
    size_t icap = 1 << 16, ni = 0; Item *items = malloc(icap * sizeof(Item));
    #define ADD(T_, K_, E_, I0_, I1_) do { if (ni == icap) { icap *= 2; items = realloc(items, icap * sizeof(Item)); } items[ni++] = (Item){T_, K_, E_, I0_, I1_}; } while (0)
    if (mode & 4) for (int k = 0; k < n; k++) for (unsigned E = 0; E < fullmask; E++) if (__builtin_popcount(E) == k)
        for (size_t i0 = 0; i0 < cnt[k]; i0 += 65536) ADD(0, k, E, i0, i0 + 65536 < cnt[k] ? i0 + 65536 : cnt[k]);
    if (mode & 19) for (size_t i0 = 0; i0 < cnt[n - 1]; i0 += 1024) ADD(1, n - 1, 0, i0, i0 + 1024 < cnt[n - 1] ? i0 + 1024 : cnt[n - 1]);
    size_t mine = 0; for (size_t i = 0; i < ni; i++) if ((long)(i % M) == rr) mine++;
    fprintf(stderr, "mode %d: %zu full reps, %zu subset reps, %zu work items, this slice %zu (r=%ld of M=%ld), %d threads\n", mode, nF, nP, ni, mine, rr, M, omp_get_max_threads());

    u64 Ecnt[MAXN] = {0}, Esum[MAXN] = {0};
    u64 tF = 0, pF = 0, tU = 0, pU = 0, PP = 0, Xbf = 0, seenFull = 0, seenSub = 0, nKill = 0, nPass = 0, nExact = 0;
    size_t done = 0; double t1 = omp_get_wtime();
    #pragma omp parallel
    {
        u64 ltF = 0, lpF = 0, ltU = 0, lpU = 0, lPP = 0, lX = 0, lsf = 0, lss = 0, lk = 0, lpz = 0, lex = 0, lsg = 0, lE[MAXN] = {0};
        u64 *Sb = malloc((ECAP + EXTMAX) * 8), Bp[NBP];
        u8 *Pb = malloc(ECAP + EXTMAX), *Db = malloc(ECAP + EXTMAX), *Ub = malloc(ECAP + EXTMAX);
        u64 *S0 = malloc(4096 * 8);
        u8 (*Dl)[128] = malloc(NBP * 128 + 32), (*cD)[128] = malloc(NBP * 128), (*Ul)[128] = malloc(NBP * 128 + 32), Us[160], Bpos[NBP];
        int nD[NBP], nU[NBP];
        #pragma omp for schedule(dynamic, 1) nowait
        for (size_t it = 0; it < ni; it++) {
            if ((long)(it % M) != rr) continue;
            Item w = items[it];
            if (w.type == 0) {                       // B on the proper subset E, against A on proper subsets
                int el[MAXN], m = 0; for (int x = 0; x < n; x++) if (w.E >> x & 1) el[m++] = x;
                u8 sp[256]; for (unsigned mk = 0; mk < 256; mk++) { unsigned v = 0; for (int y = 0; y < w.k; y++) if (mk >> y & 1) v |= 1u << el[y]; sp[mk] = v; }
                for (size_t i = w.i0; i < w.i1; i += 4096) {
                    size_t e = i + 4096 < w.i1 ? i + 4096 : w.i1; int nb = 0;
                    for (size_t j = i; j < e; j++) { u64 R = P[w.k][j], S = 0; for (int x = 0; x < w.k; x++) S |= (u64)sp[(R >> (8 * x)) & 0xff] << (8 * el[x]); S0[nb++] = S; }
                    for (size_t a = 0; a < nP; a++) { const Rep *ar = &Ap[a]; u64 ok = 0; for (int j = 0; j < nb; j++) ok += chk_gen(S0[j], w.E, ar, n); lPP += ar->W * ok; }
                    lss += nb;
                }
            } else {                                 // B on all n points, produced as extensions of B'
                size_t i = w.i0;
                while (i < w.i1) {
                    int nbp = 0, ne = 0;
                    while (i < w.i1 && nbp < NBP && ne < ECAP && !((mode & 18) && nbp >= 64)) {
                        u64 R = P[n - 1][i++]; Bp[nbp] = R; Bpos[nbp] = is_poset(R, n - 1);
                        if (mode & 1) {
                            dulist(R, n - 1, Dl[nbp], cD[nbp], &nD[nbp], Ul[nbp], &nU[nbp]);
                            // bookkeeping, independent of A: number of extensions of B', and for each k the number
                            // that keep the first k points up-closed (checked against the e(.,.) totals of mode 8)
                            unsigned okk = 1;
                            for (int k = 1; k < n; k++) { int good = 1; for (int x = 0; x < k; x++) if (((R >> (8 * x)) & 0xff) >> k) good = 0; okk |= (unsigned)good << k; }
                            for (int a = 0; a < nD[nbp]; a++) {
                                unsigned cu = 0; for (int b = 0; b < nU[nbp]; b++) cu += !(Ul[nbp][b] & ~cD[nbp][a]);
                                lsg += cu;
                                for (int k = 0; k < n; k++) if ((okk >> k & 1) && !(Dl[nbp][a] & ((1u << k) - 1))) lE[k] += cu;
                            }
                        }
                        if (mode & 18) ne += extend(R, n - 1, Bpos[nbp], 0, Sb + ne, Pb + ne, Db + ne, Ub + ne);
                        nbp++;
                    }
                    lsf += ne;
                    if (mode & 1) for (size_t a = 0; a < nF; a++) {
                        const Rep *ar = &Af[a]; u64 ok = 0, okp = 0; unsigned Y = ar->Y, az = ar->az, Xm = Mold & ~Y;
                        for (int j = 0; j < nbp; j++) {
                            u64 bp = Bp[j]; unsigned f = 0, g = 0, l = 0, h = Mold, q = 0; int dead = 0;
                            for (int x = 0; x < z; x++) {
                                unsigned bx = (bp >> (8 * x)) & 0xff, t = ar->TA[bx] & Mold;
                                u64 v = bp & ar->sel[x]; v |= v >> 32; v |= v >> 16; v |= v >> 8; unsigned s = (u8)v;
                                if (Y >> x & 1) { if (s & ~t) { dead = 1; break; } l |= t & ~s; h &= t; }
                                else {
                                    if (s != t) { if (s != (t | az)) { dead = 1; break; } f |= 1u << x; }
                                    else if (az & ~t) g |= 1u << x;
                                    if (bx & Y) q |= 1u << x;
                                }
                            }
                            if (dead || (l & ~h) || (f & g)) { lk++; continue; }
                            lpz++;
                            u64 v = bp & ar->sel[z]; v |= v >> 32; v |= v >> 16; v |= v >> 8; unsigned sz = (u8)v;   // points B'-above az
                            int nus = 0;                 // condition at the new point:  A-up(U) u az = B'-up(az) u U
                            for (int b0 = 0; b0 < nU[j]; b0 += 32) {
                                unsigned m = scan32(Ul[j] + b0, nU[j] - b0, l, h);
                                while (m) { unsigned U = Ul[j][b0 + __builtin_ctz(m)]; m &= m - 1; if (((ar->TA[U] & Mold) | az) == (sz | U)) Us[nus++] = U; }
                            }
                            if (!nus) continue;
                            u64 okd = 0; int needp = Bpos[j] & ar->poset; unsigned ng = ~g & 0xff;
                            for (int d0 = 0; d0 < nD[j]; d0 += 32) {
                                unsigned md = scan32(Dl[j] + d0, nD[j] - d0, f, ng);
                                while (md) {
                                    int d = d0 + __builtin_ctz(md); md &= md - 1; unsigned D = Dl[j][d];
                                    // z-coordinate condition: x has a D-point A-above it  <=>  x in D or x has a Y-point B'-above it
                                    unsigned dn = ar->dlo[D & 15] | ar->dhi[D >> 4];
                                    if ((dn & Xm) != ((D | q) & Xm)) continue;
                                    unsigned cd = cD[j][d];
                                    if (!verify) {
                                        for (int b0 = 0; b0 < nus; b0 += 32) {
                                            ok += __builtin_popcount(scan32(Us + b0, nus - b0, 0, cd));
                                            if (needp) okd += __builtin_popcount(scan32(Us + b0, nus - b0, 0, cd & ~D));
                                        }
                                    } else for (int b = 0; b < nus; b++) {
                                        unsigned U = Us[b]; if (U & ~cd) continue;
                                        ok++; okd += !(D & U);
                                        u64 B = bp | ((u64)(U | (1u << z)) << (8 * z));
                                        for (int x = 0; x < z; x++) if (D >> x & 1) B |= (u64)1 << (8 * x + z);
                                        if (!chk_full(B, ar, n)) { fprintf(stderr, "VERIFY FAILED: counted a pair that does not commute\n"); exit(2); }
                                        lex++;
                                    }
                                }
                            }
                            if (Bpos[j]) okp += okd;
                        }
                        ltF += ar->W * ok; if (ar->poset) lpF += ar->W * okp;
                    }
                    if (mode & 2) for (size_t a = 0; a < nF; a++) {
                        const Rep *ar = &Af[a]; u64 ok = 0, okp = 0;
                        for (int e = 0; e < ne; e++) { int c = chk_full(Sb[e], ar, n); ok += c; okp += c & Pb[e]; }
                        ltU += ar->W * ok; if (ar->poset) lpU += ar->W * okp;
                    }
                    if (mode & 16) for (size_t a = 0; a < nP; a++) {
                        const Rep *ar = &Ap[a]; u64 ok = 0;
                        for (int e = 0; e < ne; e++) ok += chk_gen(Sb[e], fullmask, ar, n);
                        lX += ar->W * ok;
                    }
                }
            }
            #pragma omp critical
            { done++; if (done % (mine / 40 + 1) == 0 || done == mine) { double el2 = omp_get_wtime() - t1; fprintf(stderr, "  %zu/%zu items, %.0f s elapsed, about %.0f s left\n", done, mine, el2, el2 * (mine - done) / done); fflush(stderr); } }
        }
        #pragma omp critical
        { tF += ltF; pF += lpF; tU += ltU; pU += lpU; PP += lPP; Xbf += lX; seenFull += (mode & 18) ? lsf : lsg; seenSub += lss; for (int k = 0; k < n; k++) Ecnt[k] += lE[k]; if ((mode & 18) && (mode & 1) && lsf != lsg) { fprintf(stderr, "extension counts disagree\n"); exit(2); } nKill += lk; nPass += lpz; nExact += lex; }
        free(Sb); free(Pb); free(Db); free(Ub); free(S0); free(Dl); free(cD); free(Ul);
    }
    double tloop = omp_get_wtime() - t1;

    // ---- X by formula (not sliced; done by the slice r = 0)
    u64 X = 0; int haveX = 0;
    if ((mode & 8) && rr == 0) {
        for (int k = 0; k < n; k++) {
            u64 *e = malloc(cnt[k] * 8); unsigned forbid = (1u << k) - 1;
            #pragma omp parallel
            {
                u64 *arena = malloc((size_t)MAXN * EXTMAX * 8);
                #pragma omp for schedule(dynamic, 64)
                for (size_t i = 0; i < cnt[k]; i++) e[i] = ecnt(P[k][i], k, forbid, n - k, arena);
                free(arena);
            }
            if (k == 0 && e[0] != T_known[n]) { fprintf(stderr, "e(empty, n) != number of preorders\n"); return 1; }
            u64 Sk = 0;
            for (size_t a = 0; a < ncls[k]; a++) {
                Rep ra; make_rep(&ra, rep[k][a], k > 0 ? k : 1, k, 0); u64 s = 0;
                #pragma omp parallel for reduction(+:s) schedule(static)
                for (size_t i = 0; i < cnt[k]; i++) if (chk_full(P[k][i], &ra, k)) s += e[i];
                Sk += orb[k][a] * s;
            }
            for (size_t i = 0; i < cnt[k]; i++) Esum[k] += e[i];
            X += binom(n, k) * Sk; free(e);
        }
        haveX = 1;
    }

    printf("n=%d slice %ld/%ld mode=%d lastpt=%d\n", n, rr, M, mode, strategy);
    if (mode & 19) printf("  full operators seen = %llu\n", (unsigned long long)seenFull);
    if (mode & 1) printf("  shortcut:    t = %llu   p = %llu   (pairs (A,B') skipped %llu, passed %llu = %.2f%%, re-tested %llu)\n", (unsigned long long)tF, (unsigned long long)pF,
                         (unsigned long long)nKill, (unsigned long long)nPass, 100.0 * nPass / (double)(nKill + nPass + !(nKill + nPass)), (unsigned long long)nExact);
    if (mode & 1) { printf("  E[k] from extensions:"); for (int k = 0; k < n; k++) printf(" %llu", (unsigned long long)Ecnt[k]); printf("\n"); }
    if (mode & 2) printf("  plain test:  t = %llu   p = %llu\n", (unsigned long long)tU, (unsigned long long)pU);
    if (mode & 4) printf("  PP = %llu   (subset operators seen = %llu)\n", (unsigned long long)PP, (unsigned long long)seenSub);
    if (haveX) { printf("  X (formula) = %llu\n  E[k] from e(.,.):     ", (unsigned long long)X); for (int k = 0; k < n; k++) printf(" %llu", (unsigned long long)Esum[k]); printf("\n"); }
    if (mode & 16) printf("  X (direct)  = %llu\n", (unsigned long long)Xbf);
    if (M == 1 && (mode & 13) == 13) printf("  RESULT n=%d  t=%llu  c=%llu  p=%llu\n", n, (unsigned long long)tF, (unsigned long long)(tF + 2 * X + PP), (unsigned long long)pF);
    printf("  loop %.0f s, total %.0f s\n", tloop, omp_get_wtime() - t0);
    return 0;
}
