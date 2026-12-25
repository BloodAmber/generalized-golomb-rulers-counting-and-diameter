"""Independent small checks for the two cut models of Section 11."""
from collections import Counter, defaultdict
from itertools import combinations, groupby, product

from check_frontier import _gen_valid_perms, stage


def traces(table, start=0):
    if not any(table.values()):
        return int(start == 0)
    total = 0
    for a, b in table:
        if a == start and table[a, b]:
            table[a, b] -= 1
            total += traces(table, b)
            table[a, b] += 1
    return total


def check_join(T, c, h, stock):
    def label(x):
        return x if x <= T-c+h else 0

    def split(word):
        runs = [(early, tuple(g)) for early, g in groupby(word, lambda x: stage(x, T) < c)]
        if not runs[0][0]:
            runs.insert(0, (True, ()))
        if not runs[-1][0]:
            runs.append((True, ()))
        sides = [defaultdict(list), defaultdict(list)]
        for k in range(0, len(runs), 2):
            w = runs[k][1]
            a = 0 if k == 0 else 1+label(w[0] if w else 0)
            b = 0 if k == len(runs)-1 else -1-label(w[-1] if w else 0)
            sides[0][a, b].append(w)
            if k:
                sides[1][prev, a].append(runs[k-1][1])
            prev = b
        return tuple(tuple(sorted((e, tuple(v)) for e, v in side.items())) for side in sides)

    words = Counter(split(w) for w in _gen_valid_perms(stock, T))
    left, right = map(set, zip(*words))
    for x, y in product(left, right):
        table = {e: len(v) for e, v in x+y}
        assert traces(table) == words[x, y]
    print("join", T, c, h, sum(words.values()), "words,", len(left)*len(right), "systems")


def check_adjacent():
    # h=2, n=1. Permute the high letters, then place eight lows in distinct slots.
    # Only the slots touching 7 or 8 can change either of the tested rows.
    hist = Counter()
    for highs in _gen_valid_perms({7: 1, 8: 1, 10: 8}, 10):
        a, b = highs.index(7), highs.index(8)
        for used in combinations(range(11), 8):
            for early in combinations(used, 4):
                late = set(used).difference(early)
                L = tuple((i in early) + (i+1 in early) for i in (a, b))
                R = tuple((i in late) + (i+1 in late) for i in (a, b))
                hist[L, R] += 1
    assert sum(hist.values()) == 1039500
    box = list(product((0, 2), repeat=2))
    matrix = [[hist[x, (2-y[0], 2-y[1])] for y in box] for x in box]
    for i, row in enumerate(matrix):
        assert row[i] and not any(row[:i])
    print("adjacent rows", matrix)


def check_slots(d, n):
    T, c = 10*d+4, 3*d+1
    base = T-c+1
    D = base+2*d
    for X in product(range(n+1), repeat=d*d):
        w = []
        for i, j in product(range(d), repeat=2):
            a, b = base+i, base+d+j
            x = X[i*d+j]
            w += [T,a,b,T,D,T]*x + [T,a,D,T,b,T]*(n-x)
        # Scan every possible row placement using only the observed distance columns.
        hits = []
        for i in range(d):
            ok = []
            for slots in combinations(range(len(w)+1), d*n):
                counts = Counter(c+i+w[t]-T for s in slots for t in (s-1,s)
                                 if 0 <= t < len(w) and c+i+w[t]-T <= 3*d)
                row = tuple(counts[d+1+i+j] for j in range(d))
                if counts[1+2*i] == d*n and sum(row)+counts[2*d+1+i] == d*n:
                    ok.append((slots, row))
            assert len(ok) == 1 and ok[0][1] == X[i*d:(i+1)*d]
            hits.extend(ok[0][0])
        assert len(set(hits)) == d*d*n
    print("slot identity of order", (n+1)**(d*d))


if __name__ == "__main__":
    check_join(6, 3, 2, {4: 3, 3: 3, 2: 1})
    check_join(10, 4, 2, {7: 2, 8: 1, 10: 1, 4: 2, 6: 1})
    check_join(8, 3, 1, {4: 3})
    check_adjacent()
    for case in [(1, 1), (1, 2), (1, 3), (2, 1)]:
        check_slots(*case)
