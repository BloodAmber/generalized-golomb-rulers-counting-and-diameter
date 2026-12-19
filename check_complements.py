"""Compare the joint complement counts with exhaustive adjacency-word counts."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod


def histogram(stock):
    k = len(stock)
    remaining = [0, *stock]
    hits = [0] * (k // 2)
    counts = Counter()

    def visit(prev, left):
        if not left:
            counts[tuple(hits)] += 1
            return
        for x in range(k + 1 - prev, k + 1):
            if not remaining[x]:
                continue
            increment = 2 * prev < k + 1 and prev + x == k + 1
            if increment:
                hits[prev - 1] += 1
            remaining[x] -= 1
            visit(x, left - 1)
            remaining[x] += 1
            if increment:
                hits[prev - 1] -= 1

    visit(k, sum(stock))
    return counts


def verify(stock):
    counts = histogram(stock)
    total = sum(counts.values())
    if not total:
        return 0
    laws = []
    for i in range(1, len(stock) // 2 + 1):
        available = 1 + sum(stock[-i:]) - sum(stock[: i - 1])
        targets, draws = stock[-i], stock[i - 1]
        assert available >= max(targets, draws)
        laws.append([
            Fraction(comb(targets, r) * comb(available - targets, draws - r),
                     comb(available, draws))
            for r in range(draws + 1)
        ])
    for outcome in product(*(range(len(law)) for law in laws)):
        predicted = prod(law[r] for law, r in zip(laws, outcome))
        assert Fraction(counts[outcome], total) == predicted, (stock, outcome)
    return total


if __name__ == "__main__":
    cases = words = 0
    for k in range(2, 8):
        for stock in product(range(3), repeat=k):
            if 0 < sum(stock) <= 9:
                count = verify(stock)
                cases += bool(count)
                words += count
    print(f"Checked {cases} feasible inventories and {words} adjacency words.")
