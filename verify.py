"""Independent finite checks. Run with Python 3.10+ and no external packages.

Trees are unordered tuples of child trees. Vertices in a shape are numbered
in preorder. We keep every vector of weights, including on symmetric trees.
The game code computes total scores directly, with all legal nonempty moves.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product


def trees(limit):
    by_size = {1: [()]}
    for n in range(2, limit + 1):
        options = [(k, shape) for k in range(1, n) for shape in by_size[k]]

        def fill(left, start=0):
            if not left:
                yield ()
                return
            for j in range(start, len(options)):
                size, shape = options[j]
                if size > left:
                    break
                for rest in fill(left - size, j):
                    yield (shape,) + rest

        by_size[n] = list(fill(n - 1))
    return by_size


def parents(tree):
    out = []

    def visit(t, parent):
        v = len(out)
        out.append(parent)
        for child in t:
            visit(child, v)

    visit(tree, -1)
    return tuple(out)


def children_sums(p, w):
    a = [0] * len(p)
    for i in range(1, len(p)):
        a[p[i]] += w[i]
    return a


def losses(p, w):
    s = children_sums(p, w)
    t = children_sums(p, s)
    return [max(0, a + b - r) for a, b, r in zip(s, t, w)]


def repair(p, w):
    s = children_sums(p, w)
    t = children_sums(p, s)
    out, passed = [], []
    for i, r in enumerate(w):
        keep = passed[p[i]] if i else Q(1)
        out.append(keep * r)
        load = s[i] + t[i]
        passed.append(keep * Q(r, max(r, load)))
    return out


def nonempty_subsets(mask):
    s = mask
    while s:
        yield s
        s = (s - 1) & mask


def game(p):
    states = range(1 << len(p))
    independent = {
        m for m in states if all(
            not (m >> i & 1 and m >> p[i] & 1) for i in range(1, len(p))
        )
    }
    replies = [[i for i in nonempty_subsets(m) if i in independent] for m in states]
    options = [[(m, [s ^ i for i in replies[m]]) for m in nonempty_subsets(s)]
               for s in states]

    def score(w):
        mass, value = [0] * len(states), [0] * len(states)
        for s in states[1:]:
            bit = s & -s
            mass[s] = w[bit.bit_length() - 1] + mass[s ^ bit]
            value[s] = max(mass[m] + min(value[t] for t in after)
                           for m, after in options[s])
        return value[-1]

    return score


@cache
def fib(n):
    return n if n < 2 else fib(n - 1) + fib(n - 2)


def check(p, w, score):
    n = len(w)
    W, R, E = sum(w), w[0], score(w) - sum(w)
    C, K = W - R - E, sum(losses(p, w))
    assert E >= 0 and 0 <= C <= K <= 16 * C
    assert (K == 0) == (C == 0)
    m = 2 * W - R
    # Compare 2 E <= (3 - sqrt(5)) m by integer arithmetic.
    assert 3 * m >= 2 * E and (3 * m - 2 * E)**2 >= 5 * m**2
    v = repair(p, w)
    assert v[0] == R and all(0 < a <= b for a, b in zip(v, w))
    assert not any(losses(p, v))
    assert C <= W - sum(v) <= 2 * K
    assert fib(n) * sum(v) <= (fib(n + 2) - 1) * R
    return E, K, C


def main():
    count, saturated, largest = 0, 0, Q(0)
    families = trees(6)
    assert [len(g) for g in families.values()] == [1, 1, 2, 4, 9, 20]
    for n, shapes in families.items():
        for shape in shapes:
            p = parents(shape)
            score = game(p)
            for w in product((1, 2, 3), repeat=n):
                _, K, C = check(p, w, score)
                count += 1
                if C == 0:
                    saturated += 1
                else:
                    largest = max(largest, Q(K, C))
    assert count == 17157
    print(f"{count} tests, {saturated} equalities, largest K/C = {largest}")
    for n in range(1, 10):
        p = tuple(range(-1, n - 1))
        w = tuple(fib(i) for i in range(n, 0, -1))
        assert check(p, w, game(p)) == (sum(w) - w[0], 0, 0)
    p = (-1, 0, 1, 0, 3, 4)
    w = (2, 1, 1, 2, 1, 1)
    E, K, C = check(p, w, game(p))
    assert (E, K, C) == (5, 3, 1)
    assert sum(w) - sum(repair(p, w)) == Q(18, 5)
    print(f"Fibonacci paths through order 9 passed. Six-vertex path score {sum(w)+E}.")


if __name__ == "__main__":
    main()
