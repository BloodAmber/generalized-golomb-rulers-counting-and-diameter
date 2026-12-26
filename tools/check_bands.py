"""Finite checks for the support of the joint distance statistics."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations


def split(T, width, w):
    rows = [[0] * (width + 1) for _ in range(T // 2 + 1)]
    for i, x in enumerate(w):
        d = x
        for j in range(i + 1, len(w)):
            d += w[j]
            if d > T + width:
                break
            k = d - T
            r = min(T // 2, x, w[j]) if j == i + 1 else k
            rows[r][k] += 1
    return rows


def check_partition(counts, cuts):
    """Test signed local observables, simultaneously at every first-column cutoff."""
    n = sum(counts.values())
    tables = [Counter() for _ in cuts]
    direct = Counter()
    for rows, weight in counts.items():
        total, value, start = 0, 1, 0
        for table, end in zip(tables, cuts):
            hits = sum(rows[j][0] for j in range(start, end+1))
            score = sum((j+1)*(k+2)*v for j in range(start, end+1)
                        for k, v in enumerate(rows[j]) if not start or start+k <= j)
            mark = 2 - score % 5
            table[hits] += weight * mark
            total += hits
            value *= mark
            start = end+1
        direct[total] += weight * value
    poly = Counter({0: 1})
    for table in tables:
        nxt = Counter()
        for i, a in poly.items():
            for j, b in table.items():
                nxt[i+j] += a*b
        poly = nxt
    assert all(poly[k] == n**(len(cuts)-1) * direct[k] for k in poly.keys() | direct.keys())


def check_windows(T, counts, d):
    """Compare exact full-band transforms with the local ratio product."""
    n = T//2//d + 1
    layers = Counter()
    direct = Fraction()
    x = Fraction(999, 1000)
    top = max(sum(row[0] for row in rows) for rows in counts)
    for rows, count in counts.items():
        weight = count * 3**(top-sum(row[0] for row in rows))
        # Separate computation by columns. Include every crossing cell.
        direct += weight * x**sum((k+1)*sum(col) for k, col in enumerate(zip(*rows)) if k < d)
        layers[tuple(sum((k+1)*v for row in rows[j:j+d]
                         for k, v in enumerate(row[:d])) for j in range(0, len(rows), d))] += weight
    mass = sum(layers.values())

    @lru_cache(None)
    def Z(i, j):
        return sum(w*x**sum(a[i:j]) for a, w in layers.items()) / mass

    assert Z(0, n) == direct / mass
    check_ratios(n, Z)


def check_ratios(n, Z):
    q = Fraction(4, 5)
    rho = Fraction(1, 5)/q**4
    assert all(Z(i, i+1) >= Fraction(9, 10) for i in range(n))
    for m in range(n//2+1):
        approx = Fraction(1)
        for j in range(n):
            i = max(0, j-2*m)
            short = Z(i, j+1) / Z(i, j)
            full = Z(0, j+1) / Z(0, j)
            assert min(short, full) >= q
            # The determinant estimate controls both directions before taking logs.
            assert abs(full-short) <= min(short, full)*rho**m/q
            approx *= short
        assert max(approx/Z(0, n), Z(0, n)/approx) <= (1+rho**m/q)**n
        if 2*m+1 >= n:
            assert approx == Z(0, n)


def check_hard_factors(n):
    """Independent digits 0..9. Forbid adjacent low digits with varying cutoffs."""
    @lru_cache(None)
    def Z(i, j):
        ways = [1]*10
        for k in range(i, j):
            a, b = (2, 5) if k % 2 else (5, 2)
            ways = [sum(ways[a:]) if y < b else sum(ways) for y in range(10)]
        return Fraction(sum(ways), 10**(j-i+1))

    check_ratios(n, Z)


def verify(T, stock, width):
    assert 2 * width < T
    counts = Counter()
    for w in set(permutations(stock)):
        if any(x + y < T for x, y in zip(w, w[1:])):
            continue
        rows = split(T, width, w)
        direct = Counter(sum(w[i:j]) for i in range(len(w)) for j in range(i+1, len(w)+1))
        assert all(direct[T+k] == w.count(T+k) + sum(col)
                   for k, col in enumerate(zip(*rows)))
        counts[tuple(map(tuple, rows))] += 1
    n = sum(counts.values())
    assert n
    for c in range(1, T // 2 + 1):
        joint, first, second = Counter(), Counter(), Counter()
        for rows, weight in counts.items():
            a = rows[:c]
            b = tuple(v for j, row in enumerate(rows) for k, v in enumerate(row) if j >= c+k)
            joint[a, b] += weight
            first[a] += weight
            second[b] += weight
        assert len(first) * len(second) == len(joint)
        assert all(first[a] * second[b] == n * v for (a, b), v in joint.items())
        # Integer weights proportional to the change of measure with z=1/3.
        top = max(sum(row[0] for row in rows) for rows in counts)
        tilted = Counter()
        for (a, b), v in joint.items():
            hits = sum(row[0] for row in a)
            # Recover right-side column zero from the joint array shape.
            idx = 0
            for j in range(c, T//2+1):
                hits += b[idx]
                idx += min(j-c, width)+1
            tilted[a, b] = v * 3**(top-hits)
        left, right = Counter(), Counter()
        for (a, b), v in tilted.items():
            left[a] += v
            right[b] += v
        mass = sum(tilted.values())
        assert all(left[a]*right[b] == mass*v for (a, b), v in tilted.items())
    for mask in range(1 << (T//2)):
        check_partition(counts, [j for j in range(T//2) if mask >> j & 1] + [T//2])
    for d in range(1, width+2):
        check_windows(T, counts, d)
    return n


if __name__ == "__main__":
    check_hard_factors(64)
    for T, stock, h in [(20,(2,3,4,10,11,17,18,19),2),(6,(1,2,3,4,5,6,6),2),(7,(1,2,3,4,5,6,7,7),3),
                        (8,(2,3,4,5,6,7,7,8),3),(9,(1,2,3,6,7,8,9,10),3)]:
        print(T, h, verify(T, stock, h))
