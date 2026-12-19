"""Small independent checks of the exact counts. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations


@cache
def N(m, D):
    """Oriented m-gap words of span D, without translates."""
    @cache
    def visit(r, d, front, used):
        if r == 0:
            return int(d == 0)
        total = 0
        for x in range(1, d+1):
            shifted = tuple(y+x for y in front if y+x <= m)
            if any(used[y] >= y-1 for y in shifted):
                continue
            updated = list(used)
            for y in shifted:
                updated[y] += 1
            total += visit(r-1, d-x, (0,)+shifted, tuple(updated))
        return total
    result = visit(m, D, (0,), (0,)*(m+1))
    visit.cache_clear()
    return result


def interval(n):
    return 1 + sum((n-D)*N(m, D) for m in range(n) for D in range(n))


def valid(A):
    return all(v < d for d, v in Counter(y-x for x, y in combinations(A, 2)).items())


def palindrome(m, D):
    if m == 0:
        return int(D == 0)
    if m == 1:
        return int(D >= 2)
    return sum(
        valid((0,)+a+(D,)) for a in combinations(range(1, D), m-1)
        if a == tuple(D-x for x in reversed(a)))


def minimum(n):
    m = n-1
    D = next(d for d in range(m*(m+1)+1) if N(m, d))
    numerator = N(m, D)+palindrome(m, D)
    assert numerator % 2 == 0
    return D, numerator//2


if __name__ == "__main__":
    for n in range(15):
        brute = sum(valid(a) for k in range(n+1) for a in combinations(range(n), k))
        assert interval(n) == brute
        print("interval", n, brute)
    for n in range(1, 8):
        for d in range(n*(n-1)+1):
            reps = set()
            for a in combinations(range(d+1), n):
                if a[0] == 0 and a[-1] == d and valid(a):
                    reps.add(min(a, tuple(d-x for x in reversed(a))))
            if reps:
                break
        assert minimum(n) == (d, len(reps))
        print("minimum", n, d, len(reps))
