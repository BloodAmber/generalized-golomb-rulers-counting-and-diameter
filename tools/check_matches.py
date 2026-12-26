"""Check conditional matching laws against distinct adjacency-valid words."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, prod


def words(T, stock):
    remaining = list(stock)

    def visit(prev, left, w):
        if not left:
            yield w
            return
        for x in range(max(2, T-prev), len(remaining)):
            if remaining[x]:
                remaining[x] -= 1
                yield from visit(x, left-1, w+(x,))
                remaining[x] += 1

    return visit(T, sum(stock), ())


def extract(T, w):
    """Recover the unordered blocks and the actual cross-stage hits."""
    stages, scores = [], []
    for i in range(1, T//2+1):
        high = T-i
        blocks = []
        block = ()
        prev = 0
        hits = 0
        for x in w+(0,):
            if i < x < high:
                continue
            if x in (i, high):
                block += (x,)
                continue
            if (not prev or 2*prev >= T) and (not x or 2*x >= T):
                blocks.append(block)
                if block:
                    hits += int(prev == high+1 and block[0] == i)
                    hits += int(x == high+1 and block[-1] == i)
            else:
                assert not block
            prev, block = x, ()
        stages.append(tuple(sorted(blocks)))
        if i > 1:
            scores.append(hits)
    return tuple(stages), tuple(scores)


def ports(T, i, blocks):
    high = T-i
    for block in blocks:
        for x, y in zip((0,)+block, block+(0,)):
            if (not x or x == high) and (not y or y == high):
                yield (x == high) + 2*(y == high)


@lru_cache(None)
def match(rows, cols):
    """All uniform bijections of indexed copies, grouped by score."""
    if not rows:
        assert sum(cols) == 0
        return {0: 1}
    out = Counter()
    for y, count in enumerate(cols):
        if count:
            left = cols[:y]+(count-1,)+cols[y+1:]
            gain = (rows[0] & y).bit_count()
            for score, ways in match(rows[1:], left).items():
                out[score+gain] += count*ways
    return dict(out)


def direct(T, w):
    counts = Counter()
    for i in range(len(w)):
        s = 0
        for x in w[i:]:
            s += x
            if s > T+1:
                break
            counts[s] += 1
    return counts[T], counts[T+1]


def final_chunks(T, i, w):
    """Record all maximal late strings, including empty strings in open slots."""
    high = T-i
    prev = 0
    block = ()
    for x in w+(0,):
        if i <= x <= high:
            block += (x,)
            continue
        if (not prev or prev > high) and (not x or x > high):
            yield ((prev == high+1) + 2*(x == high+1),
                   0 if not block else (block[0] == i)+2*(block[-1] == i))
        else:
            assert not block
        prev, block = x, ()


def check_resampling(tables):
    for (i, rows, cols, remainder), actual in tables.items():
        law = match(rows, cols)
        scale = factorial(len(rows))
        size = sum(actual.values())
        assert set(law) == set(actual)
        for hits, ways in law.items():
            assert actual[hits] * scale == ways * size


def check_records(histogram):
    """Verify the full joint law of the three coordinates saved at each stage."""
    total = sum(histogram.values())
    marginals = [Counter() for _ in next(iter(histogram))]
    for records, count in histogram.items():
        for marginal, record in zip(marginals, records):
            marginal[record] += count
    assert len(histogram) == prod(map(len, marginals))
    for records, count in histogram.items():
        assert count * total**(len(records)-1) == prod(
            marginal[record] for marginal, record in zip(marginals, records))


def check_dominance(histogram):
    """Test every stage subset and all distinct cutoffs by integer cross products."""
    total = sum(histogram.values())
    width = len(next(iter(histogram)))
    for mask in range(1 << width):
        joint = Counter()
        for hits, count in histogram.items():
            subtotal = sum(x for j, x in enumerate(hits) if mask & (1 << j))
            joint[sum(hits), subtotal] += count
        for cutoff in {n for n, _ in joint}:
            size = sum(c for (n, _), c in joint.items() if n <= cutoff)
            for threshold in {s for _, s in joint}:
                upper = sum(c for (_, s), c in joint.items() if s >= threshold)
                both = sum(c for (n, s), c in joint.items()
                           if n <= cutoff and s >= threshold)
                assert both * total <= size * upper


def check_watch(T, i, w, saved):
    """Rotate the actual chunks and independently recount every stage and T+2."""
    target = T+2
    padded = (target,)+w+(target,)
    anchors = [k for k, x in enumerate(padded) if not i <= x <= T-i]
    edges = list(zip(anchors, anchors[1:]))
    slots = [(a, b) for a, b in edges if min(padded[a], padded[b]) > T-i]
    parts = [padded[a+1:b] for a, b in slots]
    q = T+1-i
    # Project after stage i. Compare a direct mixed-pair count with
    # its exact expectation over a uniform reassignment of whole blocks.
    high = T-i
    projected = [x for x in w if x <= i or x >= high]
    mixed = sum({a, b} == {high, q} for a, b in zip(projected, projected[1:]))
    left = sum(padded[a] == q for a, _ in slots)
    right = sum(padded[b] == q for _, b in slots)
    filtered = [tuple(x for x in part if x in (i, high)) for part in parts]
    numerator = (left * sum(l[0] == high for l in filtered if l)
                 + right * sum(l[-1] == high for l in filtered if l))
    for a, b in slots:
        x, y = padded[a], padded[b]
        close = (x == q and y <= q+1) or (y == q and x <= q+1)
        for block in set(parts):
            seams = (x+block[0], block[-1]+y) if block else (x+y,)
            cost = seams.count(target)
            assert cost <= (x <= q+1)+(y <= q+1)
            cap = ((block[0] <= i+1)+(block[-1] <= i+1) if block else int(2*i == T))
            assert cost <= cap
            assert seams.count(T+1)*cost <= int(close and bool(block)
                                                and i in (block[0], block[-1]))
    moved = dict(zip(slots, parts[1:]+parts[:1]))
    rebuilt = []
    predicted = 0
    primary = 0
    for a, b in edges:
        block = moved.get((a, b), ())
        x, y = padded[a], padded[b]
        predicted += ((x+block[0] == target)+(block[-1]+y == target)
                      if block else x+y == target)
        if block:
            primary += (x == q+1 and block[0] == i)+(y == q+1 and block[-1] == i)
        rebuilt.extend((*block, y))
    rebuilt.pop()
    predicted += sum(x+y == target for block in parts for x, y in zip(block, block[1:]))
    assert sorted(rebuilt) == sorted(w)
    pairs = Counter(zip(rebuilt, rebuilt[1:]))
    assert all(x+y >= T for x, y in pairs)
    actual = 0
    for k in range(len(rebuilt)):
        length = 0
        for x in rebuilt[k:]:
            length += x
            if length >= target:
                actual += length == target
                break
    assert actual == predicted
    assert primary == pairs[i, q+1]+pairs[q+1, i]
    center = target//2
    rest = pairs[center, target-center]
    if target % 2:
        rest += pairs[target-center, center]
    assert actual == rest + sum(pairs[j, target-j]+pairs[target-j, j]
                                for j in range(2, T//2+1))
    for j, record in enumerate(saved, 1):
        q = T-j
        early = [x for x in rebuilt if x <= j or x >= q]
        z = sum(a == b == q for a, b in zip(early, early[1:]))
        assert (pairs[j, q], pairs[q, j], z) == record
    return mixed * len(slots) - numerator


def verify(K, t):
    T = K+2
    stock = [0, 0, *range(1, K+1), t]
    grouped = defaultdict(Counter)
    histogram = Counter()
    records = Counter()
    screened = defaultdict(Counter)
    mixed_difference = Counter()
    total = 0
    for w in words(T, stock):
        stages, scores = extract(T, w)
        pair = direct(T, w)
        first = Counter(min(x, y) for x, y in zip(w, w[1:]) if x+y == T)
        assert t + sum(first.values()) == pair[0]
        histogram[tuple(first[j] for j in range(1, T//2+1))] += 1
        pairs = Counter(zip(w, w[1:]))
        saved = []
        for j in range(1, T//2+1):
            q = T-j
            early = [x for x in w if x <= j or x >= q]
            z = sum(a == b == q for a, b in zip(early, early[1:]))
            saved.append((pairs[j, q], pairs[q, j], z))
        records[tuple(saved)] += 1
        grouped[stages][scores, pair] += 1
        if pair[0] <= K+1:
            for i, hits in enumerate(scores, 2):
                mixed_difference[i] += check_watch(T, i, w, saved)
                slots = list(final_chunks(T, i, w))
                assert sum((a & b).bit_count() for a, b in slots) == hits
                rows = tuple(sorted(a for a, _ in slots))
                cols = Counter(b for _, b in slots)
                assert len(rows) == 1+t+(i-1)*(K+2-i)
                assert rows.count(3) == saved[i-2][2]
                assert cols[3] <= i-1
                j, B = i-1, K+2-i
                a = rows.count(1) + rows.count(3)
                b = rows.count(2) + rows.count(3)
                u, v = cols[1]+cols[3], cols[2]+cols[3]
                assert (B-a, B-b) == (saved[j-1][1], saved[j-1][0])
                assert (j-u, j-v) == (saved[i-1][1], saved[i-1][0])
                mean_num = a*u + b*v
                assert j * mean_num * (a+b+u+v) <= 8 * len(rows)**2
                assert 0 <= j * (2*len(rows)-mean_num) <= (
                    6+2*first[j]+2*first[i])*len(rows)
                key = i, rows, tuple(cols[j] for j in range(4)), pair[1]-hits
                screened[key][hits] += 1
        total += 1
    assert total == prod(comb(t+j*(K+1-j)+K-j, K-j) *
                         comb(1+t+j*(K+1-j)+K-j, j if 2*j < K else 0)
                         for j in range(K//2+1))
    for stages, joint in grouped.items():
        hits = Counter(x+y for stage in stages for block in stage
                       for x, y in zip(block, block[1:]))
        size = sum(joint.values())
        assert size == prod(factorial(len(stage)) //
                            prod(factorial(v) for v in Counter(stage).values())
                            for stage in stages)
        laws = []
        for i in range(2, T//2+1):
            rows = tuple(sorted(ports(T, i-1, stages[i-2])))
            cols = Counter(0 if not block else (block[0] == i)+2*(block[-1] == i)
                           for block in stages[i-1])
            assert len(rows) == sum(cols.values()) == 1+t+(i-1)*(K+2-i)
            law = match(rows, tuple(cols[j] for j in range(4)))
            normalizer = factorial(len(rows))
            assert sum(law.values()) == normalizer
            laws.append({k: Fraction(v, normalizer) for k, v in law.items()})
        assert len(joint) == prod(map(len, laws))
        for (scores, pair), count in joint.items():
            assert pair == (t+hits[T], hits[T+1]+sum(scores))
            assert count == size*prod(law[x] for law, x in zip(laws, scores))
    check_records(records)
    check_dominance(histogram)
    check_resampling(screened)
    assert all(v == 0 for v in mixed_difference.values())
    print(K, t, total, len(grouped), len(screened))


if __name__ == "__main__":
    for K in (2, 3, 4):
        for t in range(K+1 if K < 4 else 2):
            verify(K, t)
