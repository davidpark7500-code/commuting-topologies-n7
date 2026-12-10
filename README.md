# Commuting pairs of finite topologies: the n = 7 counts

Computed 2026-12-10 by Claude (an AI model made by Anthropic) at the request of David William Park.
Not yet checked by a human mathematician. Everything below can be reproduced from the two C files in about 20 minutes on a laptop.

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

- t(n): ordered pairs of topologies on {1..n} whose interior operators commute. OEIS A399775, published through n = 6. **t(7) is new.**
- c(n): the same for topologies on subsets of {1..n}. OEIS A399085, published through n = 6. **c(7) is new.**
- p(n): ordered pairs of partial orders on {1..n} that commute as relations (both topologies T0). The whole column is absent from OEIS as of 2026-12-10.

## Method

A topology on a finite set is a preorder R; N(x) = {y : x R y} is the smallest open set containing x, and the interior operator is A(S) = {x in U : N(x) is a subset of S}. Relabelling both topologies with the same permutation preserves commutation, so one representative per isomorphism class (5439 classes at n = 7) is tested against all 11161244 operators and weighted by the class size: about 6.07e10 pair tests.

## Checks

1. `commute.c` reproduces all six published terms of A399775 and of A399085.
2. `verify.c` shares no code or method with it: different generator (closure search with a hash set), different class representatives (orbits found on all operators in reverse order), different commutation test (straight from the definition A(B(S)) = B(A(S)), on [n] and its n co-atoms, which suffices because both operators preserve intersections; an `all` switch tests every subset). It also reproduces the published terms, and with `all` it does so through n = 6.
3. The two programs agree exactly on t(7), c(7), p(7).
4. Counts of preorders (1, 1, 4, 29, 355, 6942, 209527, 9535241) and of classes (1, 1, 3, 9, 33, 139, 718, 4535) match OEIS A000798 and A001930. Class sizes sum to the total.
5. Parity: every pair (A, B) with A different from B is counted with (B, A), and every A commutes with itself, so t(n) = T(n) mod 2, and likewise for c and p. All hold.

## Reproduce

```
gcc -O3 -march=native -fopenmp -o commute commute.c && ./commute 7   # about 4 min on 2 cores
gcc -O3 -march=native -fopenmp -o verify  verify.c  && ./verify 7    # about 12 min on 2 cores
```

## Context

Sequences and the n <= 6 values are due to Ha Phan Thanh Hai (OEIS A399775, A399085; preprint doi:10.5281/zenodo.24449621; code github.com/haiha-ux/commuting-preorders, which states it is limited to n <= 6).
