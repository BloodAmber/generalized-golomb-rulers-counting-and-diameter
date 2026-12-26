"""Finite checks for the support of the joint distance statistics."""
from collections import Counter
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
    return n


if __name__ == "__main__":
    for T, stock, h in [(6,(1,2,3,4,5,6,6),2),(7,(1,2,3,4,5,6,7,7),3),
                        (8,(2,3,4,5,6,7,7,8),3),(9,(1,2,3,6,7,8,9,10),3)]:
        print(T, h, verify(T, stock, h))
