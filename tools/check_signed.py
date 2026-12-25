"""Signed cycle-cover transfer for short-distance histograms."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import factorial, prod

from check_frontier import brute_hist, frontier_hist, stage


def _add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def _hit(counts, total, T):
    k = total-T
    if 0 <= k < len(counts):
        return counts[:k] + (counts[k]+1,) + counts[k+1:]
    return counts


def _blocks(stock, T, zero, whole):
    """All nonempty early blocks, or a single unrestricted linear word."""
    values, caps = tuple(stock), tuple(stock.values())
    empty = (0,)*len(values)
    layer = {(empty, 0, 0, 0, zero): 1}
    table = defaultdict(int)
    for _ in range(sum(caps)):
        nxt = defaultdict(int)
        for (used, first, a, b, hist), mass in layer.items():
            for i, x in enumerate(values):
                if used[i] == caps[i] or (b and b+x < T):
                    continue
                if not whole and not first and 2*x < T:
                    continue
                u = used[:i]+(used[i]+1,)+used[i+1:]
                z = _hit(hist, b+x, T) if b else hist
                if a:
                    z = _hit(z, a+b+x, T)
                nxt[u, first or x, b, x, z] += mass
        layer = nxt
        for (u, first, a, b, z), mass in layer.items():
            if (whole and u == caps) or (not whole and 2*b >= T):
                table[u, first, b, z] += mass
    return table


def _ports(old, x, signed, defer, T):
    # Before reordering, the new port is last on its own side. The opposite old list
    # has length len(old), so the deleted row and column have indices
    # len(old) and i, starting at zero.
    if defer:
        yield None, old, 1
    for i, y in enumerate(old):
        if not signed and i and y == old[i-1]:
            continue
        if y+x < T:
            continue
        weight = (-1)**(len(old)+i) if signed else old.count(y)
        yield x+y, old[:i]+old[i+1:], weight


def _append(old, x, signed):
    if signed:
        return old+(x,)
    return tuple(sorted(old+(x,)))


def _canonical(side):
    # A row or column swap in the residual determinant costs one sign.
    if len(set(side)) != len(side):
        return (), 0
    inversions = sum(x > y for i, x in enumerate(side) for y in side[i+1:])
    return tuple(sorted(side)), (-1)**inversions


def _step(state, first, last, T, block=False, root=False):
    for signed in range(1 if root else 2):
        out, inc = state[2*signed:2*signed+2]
        if block:
            choices = [((None, inc, 1), (None, out, 1))]
        else:
            defer = 2*first >= T
            choices = product(_ports(inc, last, signed, defer, T),
                              _ports(out, first, signed, defer, T))
        for (s, new_in, w), (t, new_out, v) in choices:
            if s is None:
                new_out = _append(new_out, last, signed)
            if t is None:
                new_in = _append(new_in, first, signed)
            if signed:
                new_out, a = _canonical(new_out)
                new_in, b = _canonical(new_in)
                if not a*b:
                    continue
                w *= a*b
            z = state[4]
            if s is not None:
                z = _hit(z, s, T)
            if t is not None:
                z = _hit(z, t, T)
            # If both match, deleting the first pair shifts the new
            # incoming column one place to the left.
            if signed and s is not None and t is not None:
                w = -w
            other = state[:2] if signed else state[2:4]
            pair = new_out, new_in
            yield (other+pair if signed else pair+other)+(z,), w*v*(-1 if signed else 1)


def _hide(state, upper, blank):
    sides = []
    sign = 1
    for i, side in enumerate(state[:4]):
        vals = tuple(x if x <= upper else blank for x in side)
        if i >= 2:
            vals, change = _canonical(vals)
            sign *= change
        sides.append(vals)
    return (*sides, state[4]), sign


def signed_hist(inv, T, h):
    """Exact histogram. Input multiplicities are nonnegative integers."""
    assert 0 <= 2*h < T and all(x > 0 and n >= 0 for x, n in inv.items())
    blank = T+h+1
    zero = (0,)*(h+1)
    singles = tuple(inv.get(T+k, 0) for k in range(h+1))
    early, late = Counter(), Counter()
    for x, n in inv.items():
        if n and stage(x, T) <= h:
            early[min(blank, x)] += n
        elif n:
            late[x] = n
    expand = factorial(early[blank]) // prod(factorial(n) for x, n in inv.items() if x >= blank)
    answer = defaultdict(int)
    if not late:
        if not early:
            return {zero: 1}
        for (_, _, _, z), mass in _blocks(early, T, zero, True).items():
            answer[_add(z, singles)] += expand*mass
        return dict(answer)

    # The sentinel is another blank, distinguished after expanding.
    early[blank] += 1
    expand *= early[blank]
    caps = tuple(early.values())
    blocks = _blocks(early, T, zero, False)
    layer = {((0,)*len(caps), ((), (), (), (), singles)): 1}
    seq = sorted(late.elements(), key=lambda x: (stage(x, T), -x))
    denom = prod(factorial(n) for n in late.values())
    for k in range(1, min(sum(caps), len(seq))+1):
        nxt, pool = defaultdict(int), defaultdict(int)
        for (used, state), mass in layer.items():
            for (u, a, b, z), mult in blocks.items():
                total = _add(used, u)
                if any(x > y for x, y in zip(total, caps)):
                    continue
                start = (*state[:4], _add(state[4], z))
                for new, sign in _step(start, a, b, T, block=True):
                    if total == caps:
                        pool[new] += mass*mult*sign
                    else:
                        nxt[total, new] += mass*mult*sign
        layer = nxt
        for j, x in enumerate(seq):
            if not pool:
                break
            new_pool = defaultdict(int)
            for state, mass in pool.items():
                if not mass:
                    continue
                hidden, change = _hide(state, T-stage(x, T)+h, blank)
                if not change:
                    continue
                for new, weight in _step(hidden, x, x, T, root=(j == 0)):
                    if len(new[0])+len(new[2]) <= len(seq)-j-1:
                        new_pool[new] += mass*change*weight
            pool = new_pool
        for state, mass in pool.items():
            assert not any(state[:4])
            count, rem = divmod(mass*expand, factorial(k)*denom)
            assert not rem and count >= 0
            if count:
                answer[state[4]] += count
    return dict(answer)


if __name__ == "__main__":
    checks = 0
    for T in range(1, 10):
        for h in range((T+1)//2):
            alphabet = sorted({1, 2, max(1, T//2), max(1, T-1), T, T+h+1})
            for seq in combinations_with_replacement(alphabet, 5):
                inv = Counter(seq)
                assert signed_hist(inv, T, h) == brute_hist(inv, T, h), (T, h, seq)
                checks += 1
    print(checks, "five-gap comparisons")
    cases = [
        (1, 0, {}),
        (6, 2, {1: 3, 5: 3, 3: 1}),
        (7, 2, {1: 2, 2: 1, 6: 3, 4: 1, 3: 1}),
        (12, 1, {13: 1, 14: 1, 15: 2, 8: 1, 4: 2}),
        (10**9, 1, {2: 1, 10**9-2: 2, 5*10**8: 2}),
        (12, 2, {1: 1, 11: 1, 10: 1, 13: 1, 9: 2, 3: 2, 8: 2, 4: 2, 7: 2, 5: 2, 6: 2}),
        (8, 1, {**{i+1: i for i in range(1, 7)}, 8: 3}),
    ]
    for T, h, inv in cases:
        result = signed_hist(inv, T, h)
        assert result == frontier_hist(inv, T, h), (T, h, inv)
        print(T, h, sum(result.values()), "words in", len(result), "bins")
