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


def check_early(h, n):
    T, c = 8*h+4, h+1
    cells = list(combinations(range(h), 2))
    highs = [T-1-i for i in range(h)]
    lows = [c+i for i in range(h)]

    def witness(x):
        w = [T]
        for (i, j), copies in zip(cells, x):
            for k in range(n):
                u, v = (highs[j], T) if k < copies else (T, highs[j])
                w.extend((highs[i], lows[i], u, v, T))
        return w

    stock = Counter(witness([0]*len(cells)))

    def read(w):
        early = [z for z in w if stage(z, T) < c]
        rows = Counter((min(a, b), a+b-T) for a, b in zip(w, w[1:]) if T <= a+b <= T+h)
        left, right = [], []
        for i, j in cells:
            pair = {highs[i], highs[j]}
            e = sum(a in pair and b in pair for a, b in zip(early, early[1:]))
            r = rows[lows[i], h+i-j]
            assert rows[lows[i], h] + r <= stock[lows[i]] + e
            left.append(e)
            right.append(r)
        return tuple(left), tuple(right), all(rows[l, h] == stock[l] for l in lows)

    box = list(product(range(n+1), repeat=len(cells)))
    for x in box:
        w = witness(x)
        assert Counter(w) == stock and all(a+b >= T for a, b in zip(w, w[1:]))
        assert read(w) == (x, x, True)
    if h == 2:
        hist = Counter(read(w) for w in _gen_valid_perms(stock, T))
        matrix = [[hist[x, y, True] for y in box] for x in box]
        assert all(row[i] and not any(row[i+1:]) for i, row in enumerate(matrix))
        print("early tests", sum(hist.values()), "words", matrix)
    else:
        print("early witnesses", h, n, len(box))


if __name__ == "__main__":
    check_join(6, 3, 2, {4: 3, 3: 3, 2: 1})
    check_join(10, 4, 2, {7: 2, 8: 1, 10: 1, 4: 2, 6: 1})
    check_join(8, 3, 1, {4: 3})
    check_adjacent()
    for case in [(2, 1), (2, 2), (3, 2), (4, 1)]:
        check_early(*case)
