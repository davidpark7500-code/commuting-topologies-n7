# Commuting pairs of finite topologies: the n = 7 and n = 8 counts

Computed 2026-12-10 by Claude (an AI model made by Anthropic) at the request of David William Park.
Not yet checked by a human mathematician. Everything below can be reproduced from the C files here: n = 7 in about 20 minutes and n = 8 in about 50 minutes on a 2-core machine.

## Result

| n | T(n) topologies | t(n) commuting pairs | c(n) pairs, subsets allowed | p(n) pairs of partial orders | t(n)/T(n)^2 |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 4 | 1 | 1.0000 |
| 2 | 4 | 16 | 41 | 9 | 1.0000 |
| 3 | 29 | 577 | 1179 | 271 | 0.6861 |
| 4 | 355 | 49871 | 86342 | 22735 | 0.3957 |
| 5 | 6942 | 9545484 | 14681479 | 4599671 | 0.1981 |
| 6 | 209527 | 3898813457 | 5478474381 | 2069352727 | 0.0888 |
| **7** | 9535241 | **3309680052319** | **4332859430636** | **1960781587255** | **0.0364** |
| **8** | 642779354 | **5721529746412856** | **7082200243777193** | **3768790505227643** | **0.0138** |

- t(n): ordered pairs of topologies on {1..n} whose interior operators commute. OEIS A399775, published through n = 6. **t(7) and t(8) are new.**
- c(n): the same for topologies on subsets of {1..n}. OEIS A399085, published through n = 6. **c(7) and c(8) are new.**
- p(n): ordered pairs of partial orders on {1..n} that commute as relations (both topologies T0). The whole column is absent from OEIS as of 2026-12-10.

How firmly each row is established differs. n = 7 was computed in full by two programs that share no code or method. n = 8 was computed in full by one method (run twice, see below), with exact spot checks and statistical checks by independent programs. A complete n = 8 run of the plain pair-by-pair test has not been done; it needs about 25 CPU-hours (`./commute8 8 M r 2` over all slices).

## Method

A topology on a finite set is a preorder R; N(x) = {y : x R y} is the smallest open set containing x, and the interior operator is A(S) = {x in U : N(x) is a subset of S}. Relabelling both topologies with the same permutation preserves commutation, so one representative per isomorphism class is tested against all operators and weighted by the class size. At n = 7 that is 5439 classes against 11161244 operators, about 6.07e10 pair tests (`commute.c`).

At n = 8 the same plan would need about 3e13 pair tests. `commute8.c` avoids most of them:

1. Every preorder B on 8 points is a preorder B' on 7 points plus a new point z, described by D (the points below z) and U (the points above z). Fix a class representative A and a B'. Writing out the commuting condition point by point shows that it splits into conditions on D alone and conditions on U alone, and that for most pairs (A, B') the first one or two of these conditions already fail for every D and U. Such a pair is discarded with one cheap test in place of about 67. For the pairs that survive, the admissible D and U are listed and the valid combinations counted. The conditions are written out in the comment at the top of `commute8.c`. Pair tests drop from 2.3e13 to 3.4e11.
2. c(n) = t(n) + 2 X + PP, where X counts pairs with one topology on a proper subset and the other on all points, and PP pairs with both on proper subsets. A topology A on a subset E commutes with B on all points exactly when E is up-closed in B and A commutes with B restricted to E; this turns X into weighted sums over commuting pairs on fewer points. PP is counted directly.

Pieces at n = 8: X = 615847609476090, PP = 128975278412157.

## Checks, n = 7

1. `commute.c` reproduces all six published terms of A399775 and of A399085.
2. `verify.c` shares no code or method with it: different generator (closure search with a hash set), different class representatives (orbits found on all operators in reverse order), different commutation test (straight from the definition A(B(S)) = B(A(S)), on [n] and its n co-atoms, which suffices because both operators preserve intersections; an `all` switch tests every subset). It also reproduces the published terms, and with `all` it does so through n = 6.
3. The two programs agree exactly on t(7), c(7), p(7).
4. Counts of preorders (1, 1, 4, 29, 355, 6942, 209527, 9535241) and of classes (1, 1, 3, 9, 33, 139, 718, 4535) match OEIS A000798 and A001930. Class sizes sum to the total.
5. Parity: every pair (A, B) with A different from B is counted with (B, A), and every A commutes with itself, so t(n) = T(n) mod 2, and likewise for c and p. All hold.

## Checks, n = 8

1. `commute8.c` run with every mode at once (`./commute8 n 1 0 31`) computes t and p by the shortcut and by the plain test, and X by the formula and by direct count. For n = 2..7 all agree with each other and with the values above.
2. Shortcut against plain test at n = 8 on five samples (slices 7/400, 211/400 and 77/200, plus the first and the last chunk of the 7-point list, which hold the sparsest and densest B'): identical partial sums for t and p. Together about 1% of all B', each against all 35979 classes.
3. Second complete run with the opposite labelling of every class (`LASTPT=4`: the split-off point z has the most points below it; the first run used the point with the fewest comparable points). None of the 32 slice subtotals coincide between the runs; the totals are identical (`n8_slices.csv`).
4. `na8.c`, which shares no code with `commute8.c` and tests A o B = B o A as relations, counts for one given A the commuting B among all 642779354. For six classes spread over the list it returns 270840103, 3969301, 3369157, 8558976, 2914055, 3932510, identical to the shortcut's count for those classes.
5. On one slice every pair counted by the shortcut was re-tested with the plain test (`VERIFY=1`): 1154920940 pairs, all commute.
6. Monte Carlo from the definitions, independent code (`mc8.c`: relations; `mc8c.c`: interior operators on all 256 subsets), 10^7 random pairs each:
   t(8) ~ 5.737e15 +- 0.015e15 and 5.715e15 +- 0.017e15; p(8) ~ 3.779e15 +- 0.012e15; c(8) ~ 7.063e15 +- 0.019e15.
   Each exact value is within about one standard error. The same programs give the known values at n = 5, 6, 7 within error. This rules out an error larger than about half a percent; it cannot see a small one.
7. The class list at n = 8 has 35979 classes (A001930) whose sizes sum to 642779354 (A000798); 16999 of them are partial orders (A000112) with sizes summing to 431723379 (A001035).
8. Bookkeeping: the extensions generated sum to 642779354; the number of 8-point preorders in which the first k points are up-closed, for k = 0..7, comes out the same from the extension side and from the formula side (642779354, 185726958, 81909944, 51110840, 43801330, 51110840, 81909944, 185726958).
9. Parity as for n = 7: t(8) even, c(8) odd, p(8) odd. All hold.

## Reproduce

```
gcc -O3 -march=native -fopenmp -o commute commute.c && ./commute 7     # about 4 min on 2 cores
gcc -O3 -march=native -fopenmp -o verify  verify.c  && ./verify 7      # about 12 min on 2 cores
gcc -O3 -march=native -fopenmp -o commute8 commute8.c && ./run8.sh     # n = 8, about 50 min on 2 cores, resumable
gcc -O3 -march=native -o mc8 mc8.c -lm && ./mc8 8 10000000             # Monte Carlo for t(8), p(8)
gcc -O3 -march=native -o mc8c mc8c.c -lm && ./mc8c 8 10000000          # Monte Carlo for c(8)
```

## Context

Sequences and the n <= 6 values are due to Ha Phan Thanh Hai (OEIS A399775, A399085; preprint doi:10.5281/zenodo.24449621; code github.com/haiha-ux/commuting-preorders, which states it is limited to n <= 6).
