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
    return n


if __name__ == "__main__":
    for T, stock, h in [(6,(1,2,3,4,5,6,6),2),(7,(1,2,3,4,5,6,7,7),3),
                        (8,(2,3,4,5,6,7,7,8),3),(9,(1,2,3,6,7,8,9,10),3)]:
        print(T, h, verify(T, stock, h))
