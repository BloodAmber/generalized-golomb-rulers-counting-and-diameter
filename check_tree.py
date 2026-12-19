"""Exact checks for the averaged tree formula. Only Python's standard library."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod


def det(a):
    a = [[Q(x) for x in row] for row in a]
    ans = Q(1)
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            ans = -ans
            a[i], a[j] = a[j], a[i]
        ans *= a[i][i]
        for j in range(i+1, len(a)):
            c = a[j][i] / a[i][i]
            for k in range(i+1, len(a)):
                a[j][k] -= c * a[i][k]
    return ans


def base(k, t):
    n = k + int(t > 0)
    a = [[int(i < k and j < k and i+j+2 > k) for j in range(n)] for i in range(n)]
    for i in range(t):
        j = k-1-i
        a[i][j] -= 1
        a[i][k] += 1
        a[k][j] += 1
    return a


def tree(a, root):
    keep = [i for i in range(len(a)) if i != root]
    return det([[(sum(a[i]) if i == j else 0)-a[i][j] for j in keep] for i in keep])


def formula(k, t):
    s = k*(k+1)//2
    # Regularized determinant in unnormalized coordinates, divided by det D.
    return det([[(i if i == j else 0) - int(i+j > k) + Q(i*j, s)
                 + int(i <= t and i+j == k+1)
                 - (Q(1, t) if i <= t and j > k-t else 0)
                 for j in range(1, k+1)] for i in range(1, k+1)]) / factorial(k)


def reroute(a, rows, cols):
    # Uniform over the 4! labelled pairings, including repeated matrices.
    assert all(a[i][j] == 1 for i in rows for j in cols)
    for targets in permutations(cols*2):
        b = [row[:] for row in a]
        for i in rows:
            for j in cols:
                b[i][j] = 0
        for i, j in zip(rows*2, targets):
            b[i][j] += 1
        yield b


def count_routes(a):
    edges = [(i, j) for i, row in enumerate(a) for j, n in enumerate(row) for _ in range(n)]
    inputs = [[k for k, e in enumerate(edges) if e[1] == v] for v in range(len(a))]
    outputs = [[k for k, e in enumerate(edges) if e[0] == v] for v in range(len(a))]
    good = 0
    for lists in product(*(permutations(out) for out in outputs)):
        succ = dict(zip(sum(inputs, []), sum(lists, ())))
        x = succ[0]
        length = 1
        while x != 0:
            x = succ[x]
            length += 1
        good += length == len(edges)
    return Q(good, prod(factorial(len(out)) for out in outputs))


def check_balanced_graphs():
    """Include disconnected graphs and roots whose outgoing arcs share a block."""
    graphs = blocks = 0
    for cells in product(range(2), repeat=9):
        a = [list(cells[i:i+3]) for i in range(0, 9, 3)]
        degrees = list(map(sum, a))
        if not min(degrees) or degrees != list(map(sum, zip(*a))):
            continue
        graphs += 1
        value = count_routes(a)
        for root in range(3):
            assert tree(a, root) == value * prod(degrees)
        for rows, cols in product(combinations(range(3), 2), repeat=2):
            if all(a[i][j] for i in rows for j in cols):
                blocks += 1
                assert sum(count_routes(b) for b in reroute(a, list(rows), list(cols))) == 24*value
    print(f"Checked {graphs} balanced three-vertex graphs and {blocks} randomized squares.")


def main():
    check_balanced_graphs()
    for k in range(2, 15):
        s = k*(k+1)//2
        assert formula(k, 0) == (Q(k+1, k) if k % 2 == 0 else 1)
        scaled = formula(k, 0)
        for t in range(k+1):
            ell = k+1-t
            if t > 1:
                if t < ell:
                    scaled *= 1+Q(1, t*ell)
                elif t == ell:
                    scaled *= 1+Q(1, t)
                else:
                    scaled *= (1-Q(1, t*t))/(1+Q(1, t*ell))
            assert scaled == formula(k, t)
            a = base(k, t)
            value = tree(a, k-1)/prod(map(sum, a))
            assert value == formula(k, t)/s
            if k <= 4:
                assert count_routes(a) == value
            if k == 4:
                assert sum(count_routes(b) for b in reroute(a, [2, 3], [2, 3])) == 24*value
            if k == 8:
                # Two blocks sharing the same rows. Each pairing is independent.
                total = sum(tree(c, k-1) for b in reroute(a, [6, 7], [3, 4])
                            for c in reroute(b, [6, 7], [5, 6]))
                assert total == 24**2 * tree(a, k-1)
        assert scaled == (1 if k % 2 else Q(k+1, k+2))
    print("Exact checks passed for K = 2,...,14 and all partial layers.")


if __name__ == "__main__":
    main()
