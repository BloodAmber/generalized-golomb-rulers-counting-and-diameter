"""Finite consistency checks for Theorem 3. Standard Python 3.10+.

These tests check identities and small cases. No finite cut-off is used
in the asymptotic proof, and no small example is required to be typical.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial, prod


def graph(k, t):
    arcs = {(i, j) for i in range(1, k+1) for j in range(1, k+1) if i+j > k}
    for i in range(1, t+1):
        j = k+1-i
        arcs.remove((i, j))
        arcs.update([(i, k+1), (k+1, j)])
    return sorted(arcs)


def check_tours(k, t):
    arcs = graph(k, t)
    out, inc = defaultdict(list), defaultdict(list)
    for e, (i, j) in enumerate(arcs):
        out[i].append(e)
        inc[j].append(e)
    root = arcs.index((k, k))
    letters = sorted(out)
    deg = {i: len(out[i]) for i in letters}
    assert deg == {i: i for i in range(1, k+1)} | ({k+1: t} if t else {})
    assert all(len(inc[i]) == deg[i] for i in letters)
    tours = set()
    good = 0
    for orders in product(*(permutations(out[i]) for i in letters)):
        nxt = {e: f for i, order in zip(letters, orders) for e, f in zip(inc[i], order)}
        e, w = root, []
        while True:
            w.append(arcs[e][0]+1)
            e = nxt[e]
            if e == root:
                break
        if len(w) != len(arcs):
            continue
        assert tuple(w) not in tours
        tours.add(tuple(w))
        assert sum(w) == k*(k+1)*(k+2)//3+t*(k+2)
        counts = Counter()
        for start in range(len(w)):
            d = 0
            for x in w[start:]:
                d += x
                counts[d] += 1
        good += all(v < d for d, v in counts.items())
    # Independent enumeration of directed in-trees.
    nonroot = [i for i in letters if i != k]
    trees = 0
    for exits in product(*(out[i] for i in nonroot)):
        parent = {arcs[e][0]: arcs[e][1] for e in exits}
        reached = {k}
        for _ in nonroot:
            reached.update(i for i, j in parent.items() if j in reached)
        trees += len(reached) == len(letters)
    assert len(tours) == trees*prod(factorial(d-1) for d in deg.values())
    print(k, t, len(tours), good)


def check_square(b):
    counts = Counter()
    for pairing in permutations(range(b*b)):
        a = [0]*(b*b)
        for index, image in enumerate(pairing):
            a[(index//b)*b + image//b] += 1
        counts[tuple(a)] += 1
    for a, num in counts.items():
        assert num * prod(factorial(x) for x in a) == factorial(b)**(2*b)
    for i in range(b*b):
        for j in range(b*b):
            moment = sum(num*a[i]*(a[j]-(i == j)) for a, num in counts.items())
            assert moment == (factorial(b*b-2)*b*b
                              *(b-(i//b == j//b))*(b-(i%b == j%b)))
    print("square", b, "matrices", len(counts))


if __name__ == "__main__":
    print("K t tours valid")
    for k in range(2, 5):
        for t in range(k+1):
            check_tours(k, t)
    for b in (2, 3):
        check_square(b)
