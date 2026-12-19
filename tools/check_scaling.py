"""Exact checks for the nested-neighborhood product and scaled weights."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, prod


def adjacency_count(b):
    T = len(b)
    w = [i for i in range(1, T) for _ in range(b[i])]
    factors = [sum(i+j >= T for j in w)-k+2-int(2*i >= T)
               for k, i in enumerate(w, 1)]
    if any(x <= 0 for x in factors):
        return 0
    q, r = divmod(prod(factors), prod(factorial(v) for v in b))
    assert r == 0
    return q


def independent_count(b):
    T = len(b)

    @lru_cache(None)
    def dp(last, remaining):
        if not any(remaining):
            return 1
        return sum(dp(i, remaining[:i]+(v-1,)+remaining[i+1:])
                   for i, v in enumerate(remaining) if v and last+i >= T)
    return dp(T, b)


def check_scaling(b):
    T = len(b)
    M = sum(b)
    G = [0]+[M-sum(b[:i])-sum(b[:T-i]) for i in range(1, T)]
    h = [F(0)]*T
    h[-1] = F(1)
    for i in range(T-1, 1, -1):
        h[i-1] = h[i]*(1-F(b[T-i], G[i]))
    A2 = G[1]/h[1]
    a = [F(0)]+[b[i]/h[i] for i in range(1, T)]  # A times a_i
    for i in range(1, T):
        assert A2*h[i]*h[T-i] == G[i]
        assert A2*h[i] == sum(a[T-i:])
    sums = Counter()
    for x, y in product(range(1, T), repeat=2):
        if x+y < T or not a[x]*a[y]:
            continue
        pair = a[x]*a[y]/A2
        sums[x+y] += pair
        for z in range(T-y, T):
            if x+y+z < 2*T:
                sums[x+y+z] += pair*a[z]/(A2*h[y])
    assert max(sums.values()) <= max(a)


if __name__ == '__main__':
    count = 0
    for T in range(3, 8):
        for inventory in product(range(3), repeat=T-1):
            b = (0,)+inventory
            assert adjacency_count(b) == independent_count(b), b
            count += 1
    print(count, 'inventories checked')
    cases = 0
    for k, exponent in product(range(4, 17), (2, 3)):
        b = [0]+[i**exponent for i in range(1, k+1)]
        check_scaling(b)
        b[1] = 0
        for t in (1, k, (k+1)**exponent-1):
            check_scaling(b+[t])
        cases += 4
    print(cases, 'exact scaling and short-mass checks')
