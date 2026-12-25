"""Exact distance-band histograms for gap multisets under an adjacency threshold."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import factorial, prod


def stage(x, T):
    return min(x, max(0, T-x))


def _pair(a, b):
    """A slot and its reverse have identical future distance statistics."""
    return (a, b) if a <= b else (b, a)


def _slot(slots, a, b, T):
    """Record a free slot at initialization, including the two ends."""
    if (a and 2*a < T) or (b and 2*b < T):
        return slots
    table = dict(slots)
    key = _pair(a if a < T else 0, b if b < T else 0)
    table[key] = table.get(key, 0) + 1
    return tuple(sorted(table.items()))


def _seed(inv, T, h):
    # All letters above the band are mutually interchangeable here.
    stock = Counter()
    for x, n in inv.items():
        if stage(x, T) <= h:
            stock[min(x, T+h+1)] += n
    labels = sorted(stock)
    expansions = factorial(stock[T+h+1]) // prod(
        factorial(n) for x, n in inv.items() if x > T+h)
    single = tuple(inv.get(T+k, 0) for k in range(h+1))
    dp = {(tuple(stock[x] for x in labels), 0, 0, single, ()): expansions}
    for _ in range(sum(stock.values())):
        nxt = defaultdict(int)
        for (remaining, a, b, counts, slots), mass in dp.items():
            for j, x in enumerate(labels):
                if not remaining[j] or (b and b+x < T):
                    continue
                left = list(remaining)
                left[j] -= 1
                c = list(counts)
                # High-high pairs are read from surviving slots at the end.
                if b and min(2*b, 2*x) < T and T <= b+x <= T+h:
                    c[b+x-T] += 1
                if a and T <= a+b+x <= T+h:
                    c[a+b+x-T] += 1
                nxt[tuple(left), b, x, tuple(c), _slot(slots, b, x, T)] += mass
        dp = nxt
    out = defaultdict(int)
    for (_, _, b, counts, slots), mass in dp.items():
        out[counts, _slot(slots, b, 0, T)] += mass
    return out


def _batch(states, x, copies, T, h):
    for _ in range(copies):
        nxt = defaultdict(int)
        for (counts, slots), mass in states.items():
            for (a, b), multiplicity in slots:
                c, s = list(counts), dict(slots)
                if multiplicity == 1:
                    del s[a, b]
                else:
                    s[a, b] -= 1
                if 2*x >= T:
                    for key in (_pair(a, x), _pair(x, b)):
                        s[key] = s.get(key, 0) + 1
                else:
                    for y in (a, b):
                        if y and T <= y+x <= T+h:
                            c[y+x-T] += 1
                nxt[tuple(c), tuple(sorted(s.items()))] += mass*multiplicity
        states = nxt
    ways = factorial(copies)
    assert all(mass % ways == 0 for mass in states.values())
    return {key: mass // ways for key, mass in states.items()}


def _forget(states, upper):
    out = defaultdict(int)
    for (counts, slots), mass in states.items():
        table = Counter()
        for (a, b), n in slots:
            table[_pair(0 if a > upper else a, 0 if b > upper else b)] += n
        out[counts, tuple(sorted(table.items()))] += mass
    return out


def frontier_hist(inv, T, h):
    """Count distinct words by the vector of contiguous sums T through T+h."""
    assert 0 <= 2*h < T and all(x > 0 and n >= 0 for x, n in inv.items())
    inv = {x: n for x, n in inv.items() if n}
    states = _seed(inv, T, h)
    # Jump across empty stages. Always visit the final cut before closing.
    stages = {stage(x, T) for x in inv} | {T//2}
    for i in sorted(k for k in stages if k > h):
        states = _forget(states, T-i+h)
        states = _batch(states, T-i, inv.get(T-i, 0), T, h)
        if 2*i < T:
            states = _batch(states, i, inv.get(i, 0), T, h)
    hist = Counter()
    for (counts, slots), mass in states.items():
        c = list(counts)
        for (a, b), n in slots:
            if a and b and T <= a+b <= T+h:
                c[a+b-T] += n
        hist[tuple(c)] += mass
    return dict(hist)


def _gen_valid_perms(inv: dict[int, int], T: int):
    rem = {x: c for x, c in inv.items() if c > 0}
    total, word = sum(rem.values()), []

    def dfs(depth: int):
        if depth == total:
            yield tuple(word)
            return
        prev = word[-1] if word else None
        for x in sorted(rem):
            if rem[x] and (prev is None or prev + x >= T):
                rem[x] -= 1
                word.append(x)
                yield from dfs(depth + 1)
                word.pop()
                rem[x] += 1

    yield from dfs(0)


def brute_hist(inv: dict[int, int], T: int, h: int) -> dict[tuple[int, ...], int]:
    hist: dict[tuple[int, ...], int] = defaultdict(int)
    for w in _gen_valid_perms(inv, T):
        c, m = [0] * (h + 1), len(w)
        for i in range(m):
            s = 0
            for j in range(i, m):
                s += w[j]
                if s > T + h:
                    break
                if s >= T:
                    c[s - T] += 1
        hist[tuple(c)] += 1
    return dict(hist)


def main():
    cases = [
        ("empty", 1, 0, {}),
        ("empty-final", 10, 2, {4: 1, 6: 2}),
        ("late-center", 6, 2, {3: 1, 4: 2}),
        ("sparse", 10**9, 1, {2: 1, 10**9-2: 2, 5*10**8: 2}),
        ("all-early", 5, 2, {1: 1, 3: 2, 4: 1, 7: 1}),
        ("merged", 6, 2, {1: 1, 5: 1, 9: 2, 11: 1, 12: 1}),
        ("overlapping-triples", 6, 2, {1: 3, 5: 3, 3: 1}),
        ("overlapping-triples-odd", 7, 2, {1: 2, 2: 1, 6: 3, 4: 1, 3: 1}),
        ("split-high-edge", 10, 3, {1: 1, 9: 1, 6: 2, 4: 1, 5: 2}),
        ("duplicates", 8, 2, {2: 2, 6: 2, 5: 2, 3: 2, 4: 1}),
        ("infeasible-early", 6, 1, {1: 3, 5: 1}),
        ("infeasible-late", 8, 1, {1: 1, 7: 1, 6: 1, 2: 3}),
        ("center-multi", 6, 1, {1: 1, 5: 1, 4: 1, 2: 1, 3: 3}),
        ("endpoints-compress", 9, 2, {1: 1, 8: 1, 7: 1, 6: 1, 5: 1, 4: 1, 3: 1, 2: 1}),
        ("h0-boundary", 6, 0, {1: 1, 5: 1, 4: 1, 2: 1, 3: 2}),
        ("empty-early", 8, 1, {5: 2, 3: 2, 4: 2}),
        ("gaps-ge-T", 6, 2, {1: 2, 6: 1, 7: 1, 8: 1, 9: 1, 4: 1, 3: 1}),
    ]
    for name, T, h, inv in cases:
        got = frontier_hist(inv, T, h)
        exp = brute_hist(inv, T, h)
        assert got == exp, f"Mismatch on {name}: got={got}, exp={exp}"
        print(f"[PASS] {name:24s} T={T:2d} h={h} words={sum(got.values()):6d} bins={len(got):3d}")

    checked = 0
    for T in range(1, 10):
        for h in range((T+1)//2):
            alphabet = sorted({1, 2, max(1, T//2), max(1, T-1), T, T+h+1})
            for seq in combinations_with_replacement(alphabet, 5):
                inv = Counter(seq)
                assert frontier_hist(inv, T, h) == brute_hist(inv, T, h), (T, h, seq)
                checked += 1
    print(checked, "five-gap comparisons")

    nt_T, nt_h = 12, 2
    nt_inv = {1: 1, 11: 1, 10: 1, 13: 1, 9: 2, 3: 2, 8: 2, 4: 2, 7: 2, 5: 2, 6: 2}
    hist = frontier_hist(nt_inv, nt_T, nt_h)
    assert sum(hist.values()) == 15552000 and len(hist) == 533
    print("18 gaps:", sum(hist.values()), "words in", len(hist), "bins")

    # Greedy LM inventory at K=6, partial layer t=3.
    hist = frontier_hist({**{i+1: i for i in range(1, 7)}, 8: 3}, 8, 1)
    good = sum(n for (a, b), n in hist.items() if a < 8 and b < 9)
    assert (sum(hist.values()), good) == (749537153164800, 738451316526000)
    print("K=6, t=3:", good, "of", sum(hist.values()), "pass both tests")


if __name__ == "__main__":
    main()
