"""Exact checks for rooted transition tables and overlapping triples."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb, factorial, prod
from fractions import Fraction

from check_tree import det, tree


def cycle(seq):
    return tuple(zip(seq, seq[1:] + seq[:1]))


def words(stock, threshold):
    assert all(x > 0 for x in stock)
    for w in sorted(set(permutations(stock))):
        if all(i+j >= threshold for i, j in zip(w, w[1:])):
            yield (0, *w)  # unique root


def count(edges, root):
    degrees = Counter(i for i, j in edges)
    assert degrees == Counter(j for i, j in edges)
    assert degrees[root] == 1
    vertices = sorted(degrees)
    tab = Counter(edges)
    matrix = [[tab[i, j] for j in vertices] for i in vertices]
    value = (tree(matrix, vertices.index(root)) *
             prod(factorial(d-1) for d in degrees.values()) /
             prod(map(factorial, tab.values())))
    assert value.denominator == 1 and value >= 0
    return int(value)


def tables(pairs):
    # At each middle letter, match all incoming pairs to outgoing pairs.
    # Repeated copies can yield the same table, so deduplicate locally.
    blocks = []
    for b in sorted({i for i, j in pairs}):
        entering = [e for e in pairs if e[1] == b]
        leaving = [e for e in pairs if e[0] == b]
        blocks.append({tuple(sorted(zip(entering, order, strict=True)))
                       for order in permutations(leaving)})
    for choice in product(*blocks):
        yield tuple(sorted(e for block in choice for e in block))


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x / v[i] for x in v]
                break
            v = [x - v[i]*y for x, y in zip(v, basis[i], strict=True)]
    return len(basis)


def check_splices(pairs, predicted):
    states = set(pairs)
    letters = {b for a, b in pairs} - {pairs[0][1]}
    for bits in product((False, True), repeat=len(letters)):
        group = {b for b, bit in zip(sorted(letters), bits, strict=True) if bit}
        left = {i for i in states if i[1] in group}
        rows = {tuple(e for e in t if e[0] in left) for t in predicted}
        cols = {tuple(e for e in t if e[0] not in left) for t in predicted}
        assert len(rows)*len(cols) == len(predicted)
        mat = [[predicted[tuple(sorted(x+y))] for y in cols] for x in rows]
        assert rank(mat) <= comb(len(states)-1, len(left))


def verify(stock, threshold):
    hist = defaultdict(Counter)
    for seq in words(stock, threshold):
        pairs = cycle(seq)
        hist[tuple(sorted(pairs))][tuple(sorted(cycle(pairs)))] += 1
    checked = zero = 0
    for pairs, observed in hist.items():
        assert count(pairs, 0) == sum(observed.values())
        assert pairs[0][0] == 0
        predicted = Counter()
        for table in tables(pairs):
            predicted[table] = count(table, pairs[0])
            zero += predicted[table] == 0
            checked += 1
        assert predicted == observed
        check_splices(pairs, predicted)
    return len(hist), checked, zero


def two_distances(extra):
    # For these letters, sums 10 and 11 can only come from mixed pairs.
    hist = Counter()
    for seq in words((2, 3, 7, 8, 12) + extra, 10):
        d = Counter((a < b, a+b) for a, b in cycle(seq) if a and b)
        hist[tuple((d[side, 10], d[side, 11]) for side in (True, False))] += 1
    keys = sorted({x for pair in hist for x in pair})
    mat = [[hist[x, y] for y in keys] for x in keys]
    assert keys == [(0, 0), (0, 1), (1, 0), (2, 0)]
    if extra:
        assert sum(hist.values()) == 144 and det(mat) == 5832
    else:
        assert sum(hist.values()) == 36 and det(mat) == 128
        assert mat == [[0, 2, 4, 2], [2, 0, 4, 2], [4, 4, 8, 0], [2, 2, 0, 0]]
    print("Two-distance matrix", keys, mat)


if __name__ == "__main__":
    totals = Counter()
    for stock, threshold in [((), 4), ((3,)*5, 6), ((1, 1, 3, 3, 3, 4), 4),
                             ((1, 1, 2, 2, 3, 3, 4, 4), 4),
                             ((2, 3, 7, 8, 12, 12), 10)]:
        totals.update(dict(zip(("inventories", "tables", "disconnected"),
                               verify(stock, threshold), strict=True)))
    assert totals["disconnected"] > 0
    print(dict(totals))
    two_distances(())
    two_distances((12,))
