"""Check the two-direction law and the entire threshold-distance product."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, exp, factorial, fsum, lgamma, log, prod


def histogram(T, stock):
    left = [0, *stock]
    hits = [[0, 0] for _ in range(T // 2)]
    counts = Counter()

    def visit(prev, n):
        if not n:
            counts[tuple(map(tuple, hits))] += 1
            return
        for x in range(max(1, T - prev), len(left)):
            if not left[x]:
                continue
            matched = prev + x == T
            if matched:
                hits[min(prev, x) - 1][prev > x] += 1
            left[x] -= 1
            visit(x, n - 1)
            left[x] += 1
            if matched:
                hits[min(prev, x) - 1][prev > x] -= 1

    visit(T, sum(stock))
    return counts


@lru_cache(None)
def factor(R, B, n, center):
    """Labelled histories, divided by the number of ways to label copies."""
    states = Counter({(0, 0, 0): 1})
    D = R
    for j in range(B):
        nxt = Counter()
        for (p, q, z), count in states.items():
            touch = 2 * j - z
            for h, slots in enumerate((D - touch, touch)):
                assert slots >= 0
                if slots:
                    nxt[p, q, z + h] += count * slots
        D += 1
        states = nxt
    for _ in range(n):
        nxt = Counter()
        for (p, q, z), count in states.items():
            for a, b, slots in ((0, 0, D - 2*B + p + q + z), (1, 0, B - p - z),
                                (0, 1, B - q - z), (1, 1, z)):
                assert slots >= 0
                if slots:
                    nxt[p + a, q + b, z - a*b] += count * slots
        D -= 1
        states = nxt
    out = Counter()
    for (p, q, z), count in states.items():
        out[(z, 0) if center else (p, q)] += count
    labels = factorial(B) * factorial(n)
    assert all(v % labels == 0 for v in out.values())
    return {k: v // labels for k, v in out.items()}


def hyper(a, b, k):
    """Unnormalized hypergeometric coefficient polynomial, returned by degree."""
    return {j: comb(b, j) * comb(a, k-j)
            for j in range(max(0, k-a), min(b, k)+1)}


def separated_law(R, B, n):
    """Two products, including the single surviving term when n = D."""
    assert 0 < B and 0 < n <= R+B
    out = Counter()
    for shift in (0, 1):
        k = n-shift
        if k > R+B-1:
            continue
        for p, a in hyper(R, B-1, k).items():
            for q, b in hyper(R+B-1-k, k, B).items():
                out[p+shift, q] += a*b
    return dict(out)


def factors(T, stock):
    b = Counter(dict(enumerate(stock, 1)))
    R = 1 + sum(stock[T-1:])
    for i in range(1, T // 2 + 1):
        B, n = b[T-i], b[i] if 2*i < T else 0
        law = factor(R, B, n, 2*i == T)
        if law and B and n:
            assert separated_law(R, B, n) == law
        yield law
        if not law:
            return
        R += B - n


def verify(T, stock):
    hist = histogram(T, stock)
    laws = list(factors(T, stock))
    # Letters at least T form an unconstrained initial word.
    initial = factorial(sum(stock[T-1:])) // prod(map(factorial, stock[T-1:]))
    assert sum(hist.values()) == initial * prod(sum(law.values()) for law in laws)
    for outcome, count in hist.items():
        assert count == initial * prod(law[key] for law, key in zip(laws, outcome, strict=True))
    return bool(hist), sum(hist.values())


def first_product(K, t):
    """Return G(z) and z G'(z)/G(z) exactly, without constructing the joint law."""
    assert K >= 2 and 0 <= t <= K
    z = Fraction(min(K, K+1-t), K)

    def moments(a, b, k):
        terms = [(i, c*z**i) for i, c in hyper(a, b, k).items()]
        return sum(v for _, v in terms), sum(i*v for i, v in terms)

    value, slope = Fraction(1), Fraction(0)
    for j in range(1, K//2+1):
        B = K-j
        R = 1+t+j*(B+1)
        D = R+B
        if 2*j == K:
            mass, moment = moments(R, B-1, B)
            total = comb(D-1, B)
        else:
            mass = moment = Fraction(0)
            for shift in (0, 1):
                k = j-shift
                x, dx = moments(R, B-1, k)
                y, dy = moments(D-1-k, k, B)
                mass += z**shift * x*y
                moment += z**shift * ((dx+shift*x)*y+x*dy)
            total = comb(D, j)*comb(D-1, B)
        value *= mass / total
        slope += moment / mass
    return value, slope


def first_log_approx(K, t):
    """Floating-point log of the relative approximation, including rare tails."""
    value, slope = first_product(K, t)
    cutoff = K+1-t
    log_z = log(min(K, cutoff)/K)
    m = float(slope)
    if not slope:
        return 0.0
    terms = [k*(log(m)-log_z)-lgamma(k+1) for k in range(cutoff+1)]
    peak = max(terms)
    return (log(value.numerator)-log(value.denominator)-m
            + peak + log(fsum(exp(x-peak) for x in terms)))


def two_log_count(K, t):
    """Log of the asymptotic count after both tests, for K >= 2 and 0 <= t <= K."""
    if K < 2 or not 0 <= t <= K:
        raise ValueError("expected K >= 2 and 0 <= t <= K")
    terms = [first_log_approx(K, t), -log(2)]
    for j in range(K//2+1):
        slots = 1+t+j*(K+1-j)
        high = K-j
        terms.append(log(comb(slots+high-1, high)))
        if 2*j < K:
            terms.append(log(comb(slots+high, j)))
    return fsum(terms)


def three_log_count(K, t):
    """Log of the three-test asymptotic equivalent, not a finite exact count."""
    return two_log_count(K, t) - log(2)


def first_test(K, t):
    """Fraction meeting the first unsaturated capacity for the greedy LM inventory."""
    hist = Counter({0: 1})
    cutoff = K + 1 - t
    z = Fraction(min(K, cutoff), K)
    value, slope = Fraction(1), Fraction(0)
    for j, law in enumerate(factors(K + 2, [0, *range(1, K + 1), t])):
        mean = Fraction(sum((p+q)*weight for (p, q), weight in law.items()),
                        sum(law.values()))
        if 2*j == K:
            assert mean == Fraction(j*(j-1), j*j + 2*j + t)
        else:
            assert mean == Fraction(2*j*(K-j), 1 + t + K + j*(K-j))
        B = K-j
        R = 1+t+j*(B+1)
        D = R+B
        if 2*j == K:
            void = Fraction(comb(R, B), comb(D-1, B))
        else:
            void = Fraction(comb(R, j)*comb(D-1-j, B), comb(D, j)*comb(D-1, B))
        assert void == Fraction(law.get((0, 0), 0), sum(law.values()))
        tilted = [(p + q, weight * z**(p + q)) for (p, q), weight in law.items()]
        mass = sum(w for _, w in tilted)
        value *= mass / sum(law.values())
        slope += sum(k*w for k, w in tilted) / mass
        nxt = Counter()
        for (p, q), weight in law.items():
            for h, v in hist.items():
                nxt[h + p + q] += weight * v
        hist = nxt
    assert first_product(K, t) == (value, slope)
    weights = {h: v*z**h for h, v in hist.items()}
    assert value == sum(weights.values()) / sum(hist.values())
    assert slope == sum(h*w for h, w in weights.items()) / sum(weights.values())
    # Independent evaluation of the finite Poisson sum for the small test cases.
    m = float(slope)
    reference = float(value / z**cutoff) * exp(-m) * fsum(
        float(z**(cutoff-k)) * m**k / factorial(k) for k in range(cutoff+1))
    assert abs(log(reference) - first_log_approx(K, t)) < 1e-10
    passed = sum(v for h, v in hist.items() if h <= cutoff)
    assert passed*z**cutoff == sum(w*z**(cutoff-h) for h, w in weights.items() if h <= cutoff)
    mu = Fraction(sum(h*v for h, v in hist.items()), sum(hist.values()))
    for j in range(1, int(mu)+1):
        assert j*hist[j] >= mu*hist[j-1]
    return Fraction(sum(v for h, v in hist.items() if h + t < K + 2), sum(hist.values()))


if __name__ == "__main__":
    feasible = words = 0
    for T in range(3, 9):
        for stock in product(range(3), repeat=T-1):
            if sum(stock) <= 9:
                ok, count = verify(T, stock)
                feasible += ok
                words += count
    print(f"Checked {feasible} feasible inventories and {words} words.")
    for T in range(2, 6):
        for stock in product(range(3), repeat=T+1):
            if sum(stock) <= 8:
                verify(T, stock)
    for K in range(2, 14):
        for t in range(K+1):
            first_test(K, t)
            assert abs(two_log_count(K, t) - three_log_count(K, t) - log(2)) < 1e-11
    for K in (4, 8, 16, 32):
        print(K, *(float(first_test(K, t)) for t in (0, K // 2, K)))
