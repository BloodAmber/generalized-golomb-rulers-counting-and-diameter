"""Small independent checks of the exact counts. Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations


@cache
def N(m, D, horizon=None):
    """Oriented m-gap words of span D, without translates."""
    H = m if horizon is None else horizon

    @cache
    def visit(r, d, front, used):
        if r == 0:
            return int(d == 0)
        total = 0
        for x in range(1, d+1):
            shifted = tuple(y+x for y in front if y+x <= H)
            if any(used[y] >= y-1 for y in shifted):
                continue
            updated = list(used)
            for y in shifted:
                updated[y] += 1
            total += visit(r-1, d-x, (0,)+shifted, tuple(updated))
        return total
    result = visit(m, D, (0,), (0,)*(H+1))
    visit.cache_clear()
    return result


def interval(n, horizon=None):
    return 1 + sum((n-D)*N(m, D, horizon) for m in range(n) for D in range(n))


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


def any_size(m, D):
    # Up to m gaps, including the singleton when D = 0.
    twice = sum(N(r, D)+palindrome(r, D) for r in range(m+1))
    assert twice % 2 == 0
    return twice//2


def mirror_table(s, h):
    """Truncated palindromes of span s, grown from both ends toward the axis."""
    @cache
    def visit(r, remaining, front, used):
        if r == 0:
            # At a shared central mark, its incident pairs are already counted.
            offsets = front if remaining else front[1:]
            counts = [2*c for c in used]
            for a in offsets:
                for b in offsets:
                    d = a + remaining + b
                    if d > h:
                        break
                    counts[d] += 1
            return int(all(counts[d] < d for d in range(1, h+1)))
        total = 0
        for x in range(1, remaining//2 + 1):
            shifted = tuple(y+x for y in front if y+x <= h)
            updated = list(used)
            for d in shifted:
                updated[d] += 1
            if all(updated[d] < d for d in shifted):
                total += visit(r-1, remaining-2*x, (0,)+shifted, tuple(updated))
        return total
    result = sum(visit(r, s, (0,), (0,)*(h+1)) for r in range(s+1))
    visit.cache_clear()
    return result


def check_mirrors(s):
    # Enumerate the reflection orbits of individual positions independently.
    # Every choice of interior orbits determines a symmetric endpoint set.
    failures = []
    for mask in range(1 << (s//2)):
        a = {0, s}
        for x in range(1, s//2 + 1):
            if mask & (1 << (x-1)):
                a.update((x, s-x))
        counts = Counter(y-x for x, y in combinations(sorted(a), 2))
        failures.append(min((d for d, c in counts.items() if c >= d), default=s+1))
    for h in range(s+1):
        expected = sum(h < first for first in failures)
        assert mirror_table(s, h) == expected, (s, h, expected)


def check_span(s, counts):
    """Enumerate endpoint-containing sets independently of the gap recurrence."""
    reps = set()
    oriented = fixed = 0
    by_gap, symmetric = Counter(), Counter()
    for k in range(s):
        for inner in combinations(range(1, s), k):
            a = (0,) + inner + (s,)
            if not valid(a):
                continue
            oriented += 1
            by_gap[len(a)-1] += 1
            reflected = tuple(s-x for x in reversed(a))
            reps.add(min(a, reflected))
            if a == reflected:
                fixed += 1
                symmetric[len(a)-1] += 1
                left = a[:(len(a)+1)//2]
                pairs = Counter(y-x for x, y in combinations(left, 2))
                assert all(2*v < d for d, v in pairs.items())
    classes = Counter(len(a)-1 for a in reps)
    for m in range(s+1):
        assert N(m, s) == by_gap[m], (m, s)
        assert palindrome(m, s) == symmetric[m], (m, s)
        assert by_gap[m] + symmetric[m] == 2*classes[m], (m, s)
    assert counts[s+1] - 2*counts[s] + counts[s-1] == oriented
    assert sum(N(r, s) for r in range(s+1)) == oriented
    assert sum(palindrome(r, s) for r in range(s+1)) == fixed
    assert oriented + fixed == 2*len(reps)
    assert any_size(s, s) == len(reps)
    print("span", s, "oriented", oriented, "fixed", fixed, "classes", len(reps))


def check_choices(K, depth, offsets=(0,)):
    # Store all marks, including offsets beyond the transfer horizon.
    hits = Counter()
    for x in range(2, K+3):
        shifted = tuple(x+y for y in offsets)
        hits.update(shifted)
        if depth and (len(offsets) == 1 or shifted[1] >= K+2):
            check_choices(K, depth-1, (0,)+shifted)
    assert max(hits.values()) <= 2


def check_local_choices(a, K):
    # Only gaps through K are constrained. The whole suffix need not be legal.
    for b in range(1, K+1):
        for left in a:
            q = sum(left <= x < left+6*K for x in a)
            assert b*q <= 6*K+b+sum(i*(b-i) for i in range(1, b+1))


def check_cutoffs(n):
    # A subset survives exactly until its first overfull distance.
    subsets = []
    for k in range(n+1):
        for a in combinations(range(n), k):
            counts = Counter(y-x for x, y in combinations(a, 2))
            first = min((d for d, v in counts.items() if v >= d), default=n+1)
            subsets.append((a, first))
    exact = [a for a, first in subsets if n < first]
    exact_spans = Counter(a[-1] for a in exact if a and a[0] == 0)
    exact_cells = Counter((len(a)-1, a[-1]) for a in exact if a and a[0] == 0)
    for H in range(n+1):
        accepted = [a for a, first in subsets if H < first]
        assert interval(n, H) == len(accepted)
        # Every extra oriented word contributes at all its possible starts.
        truncated = Counter(a[-1] for a in accepted if a and a[0] == 0)
        excess = [truncated[s] - exact_spans[s] for s in range(n)]
        assert all(0 <= v <= len(accepted) - len(exact) for v in excess)
        assert sum((n-s)*v for s, v in enumerate(excess)) == len(accepted) - len(exact)
        if 1 <= H <= 4:
            for a in accepted:
                check_local_choices(a, H)
        spans = Counter((len(a)-1, a[-1]) for a in accepted if a and a[0] == 0)
        for m in range(n):
            for D in range(n):
                assert N(m, D, H) == spans[m, D]
                if H:
                    assert N(m, D, H) <= N(m, D, H-1), (n, H, m, D)
                extra = spans[m, D] - exact_cells[m, D]
                assert 0 <= (n-D)*extra <= len(accepted)-len(exact), (n, H, m, D)


if __name__ == "__main__":
    for s in range(21):
        check_mirrors(s)
    print("mirror counts checked for 0 <= horizon <= span <= 20")
    for K in range(1, 7):
        check_choices(K, 5)
    counts = []
    for n in range(15):
        check_cutoffs(n)
        brute = sum(valid(a) for k in range(n+1) for a in combinations(range(n), k))
        assert interval(n) == brute
        counts.append(brute)
        print("interval", n, brute)
    for s in range(1, len(counts)-1):
        check_span(s, counts)
    for n in range(1, 8):
        for d in range(n*(n-1)+1):
            reps = set()
            for a in combinations(range(d+1), n):
                if a[0] == 0 and a[-1] == d and valid(a):
                    reps.add(min(a, tuple(d-x for x in reversed(a))))
            if reps:
                break
        assert minimum(n) == (d, len(reps))
        span_reps = set()
        for k in range(1, d+2):
            for a in combinations(range(d+1), k):
                if a[0] == 0 and a[-1] == d and valid(a):
                    span_reps.add(min(a, tuple(d-x for x in reversed(a))))
        assert any_size(n-1, d) == len(span_reps)
        print("minimum", n, d, len(reps), "any size", len(span_reps))
