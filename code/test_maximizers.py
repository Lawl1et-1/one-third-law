"""Tests of C1, C2, C6 and C7 by simulation of all 2^n inputs.

Usage: python code/test_maximizers.py

1. Bubble word: the failing sets of C1, the inputs that fail only when ac and bd are both
   deleted, the formula for eps(ac,bd), syn and add.
2. One-turn words, one for each function s on {1, ..., n-2}: the lines above every crossing,
   the facts (F1)-(F4) and every set used in the proof of C6, eps >= 1, syn and add.
3. Odd-even word: its lines turn once, and it lies in the class of U(p) with s(y) = y mod 2.
4. C7: the grid lemma by brute force, and the word that attains the second largest value.
5. Lemma 11: the one-turn words are alternating, and s(y) = 1 iff the first comparator on wire y is y-1.
   (code/explore_maximizers.py tests the converse on all commutation classes.)
"""
from functools import lru_cache
from itertools import combinations
from math import comb

from lib import bubble, is_reduced_w0, normal_form, odd_even, unimodal_perms, unimodal_word


@lru_cache(None)
def start(n):
    return tuple(sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n))


def failing(word, n, skip=()):
    """Inputs that are not sorted when the letters in skip are deleted. Bit x stands for input x."""
    y = list(start(n))
    for t, i in enumerate(word):
        if t not in skip:
            y[i], y[i + 1] = y[i] & y[i + 1], y[i] | y[i + 1]
    bad = 0
    for i in range(n - 1):
        bad |= y[i] & ~y[i + 1]
    return bad


def members(mask):
    return {x for x in range(mask.bit_length()) if mask >> x & 1}


def trace(word, n):
    """Position t[p, q] of each letter pq and the set above[p, q] of lines above its crossing."""
    seq, t, above = list(range(n)), {}, {}
    for k, i in enumerate(word):
        pq = seq[i], seq[i + 1]
        t[pq], above[pq] = k, set(seq[:i])
        seq[i], seq[i + 1] = seq[i + 1], seq[i]
    return t, above


def alternating(word, n):
    """For 1 <= j <= n-2, no two consecutive letters that act on wire j are equal."""
    for j in range(1, n - 1):
        on_wire = [i for i in word if i in (j - 1, j)]
        if any(u == v for u, v in zip(on_wire, on_wire[1:])):
            return False
    return True


def syn_add(word, n):
    F = [failing(word, n, (k,)).bit_count() for k in range(len(word))]
    E = [failing(word, n, (e, f)).bit_count() - F[e] - F[f] for e, f in combinations(range(len(word)), 2)]
    return sum(v > 0 for v in E), sum(v == 0 for v in E)


def bits(it):
    return sum(1 << i for i in it)


def test_bubble(n, sets):
    w = bubble(n)
    t, above = trace(w, n)
    assert is_reduced_w0(w, n)
    k = 0
    for i in range(n - 1):
        for j in range(n - 1 - i):
            assert t[i, i + j + 1] == k and above[i, i + j + 1] == set(range(i + 1, i + j + 1))
            k += 1
    F = {pq: failing(w, n, (t[pq],)) for pq in t}
    for (i, m), mask in F.items():                                                  # C1
        assert mask == bits(x for x in range(1 << m) if x.bit_count() > i)
    for a, b, c, d in combinations(range(n), 4):                                    # C2
        both = failing(w, n, (t[a, c], t[b, d]))
        eps = both.bit_count() - F[a, c].bit_count() - F[b, d].bit_count()
        assert eps == (n - d) * sum(comb(c, r) for r in range(b, c + 1)) - sum(comb(c, r) for r in range(b + 1, c + 1))
        assert eps >= comb(c, b) >= 1
        if sets:
            only_both = both & ~(F[a, c] | F[b, d])
            assert only_both == bits(x | 1 << y for x in range(1 << c) if x.bit_count() >= b for y in range(d, n))
            assert F[a, c] & F[b, d] == bits(x for x in range(1 << c) if x.bit_count() > b)
    assert syn_add(w, n) == (comb(n + 1, 4), comb(n, 4))


def test_one_turn(n, sets):
    """All functions s on {1, ..., n-2}, realized by the words U(p)."""
    classes, quads = set(), 0
    for p in unimodal_perms(n - 1):
        w = unimodal_word(p, n)
        assert is_reduced_w0(w, n)
        classes.add(normal_form(w))
        s = {y: int(p.index(y) < p.index(n - 1)) for y in range(1, n - 1)}
        t, above = trace(w, n)
        for x, y, z in combinations(range(n), 3):
            assert (t[x, y] < t[y, z]) == (s[y] == 1)
        for (p_, q), U in above.items():                                            # Lemma 7
            assert U == {z for z in range(n) if (p_ < z < q and s[z]) or (z < p_ and not s[p_]) or (z > q and not s[q])}
        F = {pq: failing(w, n, (t[pq],)) for pq in t}
        for a, b, c, d in combinations(range(n), 4):
            quads += 1
            e, f = {(1, 1): ((a, c), (b, d)), (0, 0): ((b, d), (a, c)),
                    (1, 0): ((a, d), (b, c)), (0, 1): ((b, c), (a, d))}[s[b], s[c]]
            assert t[e] < t[f]
            both = failing(w, n, (t[e], t[f]))
            assert both.bit_count() - F[e].bit_count() - F[f].bit_count() >= 1
            if sets:
                check_sets(n, b, c, s, e, f, above, F, both)
        assert syn_add(w, n) == (comb(n + 1, 4), comb(n, 4))
    assert len(classes) == 2 ** (n - 2)
    return quads


def check_sets(n, b, c, s, e, f, above, F, both):
    """Every set and inequality in the proof of Proposition 8."""
    S = {z for z in range(b + 1, c) if s[z]}
    K0 = {z for z in range(b + 1, c) if not s[z]}
    Le, Re, Lf = above[e] | {e[0]}, above[e] | {e[1]}, above[f] | {f[0]}
    mid = set(range(b, c + 1))
    chi = lambda g, k: g[0] < k <= g[1]
    ob = lambda k: len({z for z in Lf if z < k} - Re) + len({z for z in Re if z >= k} - Lf)
    assert Le & mid == {b} | S                                                      # (F1)
    assert Lf & mid == Re & mid == S | ({b} if s[b] else set()) | ({c} if s[c] else set())      # (F2)
    assert all(ob(k) == 0 for k in range(b, c + 2))                                 # (F3)
    assert all(chi(e, k) and chi(f, k) for k in range(b + 1, c + 1))                # (F4)
    assert s[b] or (chi(f, b) and not chi(e, b))
    assert not s[c] or (chi(f, c + 1) and not chi(e, c + 1))
    subsets = lambda k, top: {bits(x) for x in combinations(range(top), k)}
    X = {k: subsets(k, min(z for z in K0 | {c} if z > k)) for k in S}
    Y = {}
    for m in K0:
        u = 1 + max(z for z in S | {b} if z < m)
        Y[m] = {(1 << u) - 1 | bits(x) for x in combinations(range(u, n), m + 1 - u)}
    # Claim 1: the common failing inputs, level by level
    common = members(F[e] & F[f])
    assert all(b < x.bit_count() <= c for x in common)
    for k in range(b + 1, c + 1):
        assert {x for x in common if x.bit_count() == k} <= {(1 << k) - 1} | X.get(k, set()) | Y.get(k - 1, set())
    total = sum(map(len, X.values())) + sum(map(len, Y.values()))
    assert len(common) <= total + 1
    # Claim 2: inputs that fail only when both letters are deleted
    H = members(both & ~(F[e] | F[f]))
    built = {x | 1 << n - 1 for k in X for x in X[k]} | {x & ~1 for m in Y for x in Y[m]}
    for m in K0:
        if m - 1 in S:
            built |= {(1 << m) - 1 & ~(1 << i) | 1 << y for i in range(m) for y in range(m, n)}
    zb = (1 << b) - 1 | 1 << n - 1 if s[b] else (1 << b + 1) - 2
    zc = (1 << c) - 1 | 1 << n - 1 if s[c] else (1 << c + 1) - 2
    assert zb != zc and zb not in built and zc not in built
    assert built | {zb, zc} <= H and len(built) >= total


def test_odd_even(n):
    w = odd_even(n)
    assert is_reduced_w0(w, n)
    t, _ = trace(w, n)
    assert all((t[x, y] < t[y, z]) == (y % 2 == 1) for x, y, z in combinations(range(n), 3))
    seq = list(range(n))                                                            # motion of the lines
    for r in range(n):
        for i in range(r % 2, n - 1, 2):
            seq[i], seq[i + 1] = seq[i + 1], seq[i]
        for y in range(n):
            q = n - 1 - y if y % 2 == 0 else y                                      # rounds before the turn
            step, end = (1, n - 1) if y % 2 == 0 else (-1, 0)
            assert seq.index(y) == (y + step * (r + 1) if r < q else end if r == q else end - step * (r - q))
    odd = [y for y in range(1, n - 1) if y % 2]
    p = odd + [n - 1] + [y for y in range(n - 2, 0, -1) if y % 2 == 0]
    assert normal_form(w) == normal_form(unimodal_word(p, n))
    assert syn_add(w, n) == (comb(n + 1, 4), comb(n, 4))


def test_grid():
    grids = 0
    for r, s in [(r, s) for r in range(1, 5) for s in range(1, 9) if r * s <= 16]:
        for v in range(1, (1 << r * s) - 1):
            rows = [v >> i * s & (1 << s) - 1 for i in range(r)]
            differ = sum(x.bit_count() * (s - x.bit_count()) for x in rows)
            for j in range(s):
                ones = sum(x >> j & 1 for x in rows)
                differ += ones * (r - ones)
            assert differ >= r + s - 2
            grids += 1
    return grids


def test_second_value(n):
    rest = list(range(2, n - 1)) + list(range(1, n - 2)) + [j for i in range(2, n - 1) for j in range(n - 1 - i)]
    assert normal_form([0, 1, 0] + rest) == normal_form(bubble(n))
    w = [1, 0, 1] + rest
    assert is_reduced_w0(w, n)
    t, _ = trace(w, n)
    for x, y, z in combinations(range(n), 3):
        assert (t[x, y] < t[y, z]) == ((x, y, z) != (0, 1, 2))
    F = {pq: failing(w, n, (t[pq],)).bit_count() for pq in t}
    for a, b, c, d in combinations(range(n), 4):
        best = max(failing(w, n, (t[e], t[f])).bit_count() - F[e] - F[f]
                   for e, f in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))))
        assert (best > 0) == ((a, b, c) != (0, 1, 2))
    assert syn_add(w, n)[0] == comb(n + 1, 4) - (n - 3)


def test_alternating(n):
    words = {}
    for p in unimodal_perms(n - 1):
        k = p.index(n - 1)
        w = unimodal_word(p, n)
        assert w == [i for r, z in enumerate(p) for i in (range(z - 1, -1, -1) if r <= k else range(n - 2, n - 2 - z, -1))]
        words[tuple(w)] = {y: p.index(y) < k for y in range(1, n - 1)}
    words[tuple(bubble(n))] = {y: True for y in range(1, n - 1)}
    words[tuple(odd_even(n))] = {y: y % 2 == 1 for y in range(1, n - 1)}
    for w, s in words.items():
        assert alternating(w, n)
        for y in range(1, n - 1):
            assert (next(i for i in w if i in (y - 1, y)) == y - 1) == s[y]


if __name__ == "__main__":
    for n in range(3, 11):
        test_bubble(n, sets=n <= 9)
    print("1. bubble word: C1, formula for eps(ac,bd), syn, add for n = 3..10; sets for n <= 9: OK", flush=True)
    for n in range(3, 10):
        quads = test_one_turn(n, sets=n <= 8)
        print(f"2. one-turn words, n={n}: {2 ** (n - 2)} classes, {quads} 4-sets, eps >= 1, syn, add"
              f"{', every set of the proof' if n <= 8 else ''}: OK", flush=True)
    for n in range(3, 11):
        test_odd_even(n)
    print("3. odd-even word, n = 3..10: one-turn with s(y) = y mod 2, syn, add: OK", flush=True)
    print(f"4. grid lemma on {test_grid()} grids: OK", flush=True)
    for n in range(4, 11):
        test_second_value(n)
    print("   second largest value C(n+1,4) - (n-3) attained for n = 4..10: OK", flush=True)
    for n in range(3, 11):
        test_alternating(n)
    print("5. one-turn words are alternating, first comparator on each wire, n = 3..10: OK")
