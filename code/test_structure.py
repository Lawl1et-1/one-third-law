"""Checks Lemmas 1 to 5 and Theorems C0, C4 and C5 against brute force.

Usage: python code/test_structure.py        (under a minute, 4 processes)

  * n = 3..6 : one word per commutation class (all 2 + 8 + 62 + 908 classes)
  * n = 7, 8 : random reduced words (random walk, not uniform)

Notation as in the paper; subsets of [n] are bitmasks.
Every brute-force quantity comes from simulating the comparators, never from phi.
"""
import random
from collections import Counter
from itertools import combinations
from multiprocessing import Pool
from lib import class_representatives, fails, is_reduced_w0


def random_word(n, rng):
    p, w = list(range(n)), []
    while len(w) < n * (n - 1) // 2:
        i = rng.choice([i for i in range(n - 1) if p[i] < p[i + 1]])
        p[i], p[i + 1] = p[i + 1], p[i]
        w.append(i)
    return w


def fail_mask(word, n, skip, W0):
    """Bitmask over the inputs x that stay unsorted (direct simulation)."""
    W = W0[:]
    for k, i in enumerate(word):
        if k not in skip:
            W[i], W[i + 1] = W[i] & W[i + 1], W[i] | W[i + 1]
    bad = 0
    for i in range(n - 1):
        bad |= W[i] & ~W[i + 1]
    return bad


class Tables:
    def __init__(self, n):
        self.n, size = n, 1 << n
        self.pop = pop = [bin(s).count("1") for s in range(size)]
        self.low = low = [(1 << j) - 1 for j in range(n + 1)]
        self.phi = [[max(pop[x & low[j]] - pop[low[j] & ~A] for j in range(n + 1))
                     for x in range(size)] for A in range(size)]
        # above[A][k][r] = mask of the x with |x| = k and phi_A(x) > r
        self.above = []
        for A in range(size):
            tab = [[0] * (n + 2) for _ in range(n + 1)]
            for x in range(size):
                for r in range(self.phi[A][x]):
                    tab[pop[x]][r] |= 1 << x
            self.above.append(tab)
        self.W0 = [sum(1 << x for x in range(size) if x >> i & 1) for i in range(n)]
        self.criterion = {}


def letters(word, n):
    """For each letter: (p, q, U) with p < q the swapped lines, U the lines above."""
    s, out = list(range(n)), []
    for i in word:
        out.append((s[i], s[i + 1], sum(1 << v for v in s[:i])))
        s[i], s[i + 1] = s[i + 1], s[i]
    return out


def check_lemma1(word, n, T, starts):
    """Heights at time t from ANY state y at time s."""
    pop, done = T.pop, 0
    for s in starts:
        seq = list(range(n))
        for i in word[:s]:
            seq[i], seq[i + 1] = seq[i + 1], seq[i]
        As = [sum(1 << v for v in seq[:j]) for j in range(n + 1)]
        for y in range(1 << n):
            state, line = [y >> i & 1 for i in range(n)], seq[:]
            cs = [sum(state[:j]) for j in range(n + 1)]
            for t in range(s, len(word) + 1):
                if t > s:
                    i = word[t - 1]
                    if state[i] > state[i + 1]:
                        state[i], state[i + 1] = state[i + 1], state[i]
                    line[i], line[i + 1] = line[i + 1], line[i]
                for m in range(n + 1):
                    Am = sum(1 << v for v in line[:m])
                    rhs = max(cs[j] - pop[As[j] & ~Am] for j in range(n + 1))
                    assert sum(state[:m]) == rhs, ("Lemma 1", word, s, t, m, y)
                    done += 1
    return done


def check_lemma2(n, T):
    """All A, x (and all B for part (c))."""
    pop, low, phi, size = T.pop, T.low, T.phi, 1 << n
    for A in range(size):
        for x in range(size):
            k = pop[x]
            top = pop[A & low[k]]
            a1 = any(low[j] & ~x == 0 and A & low[k] & ~low[j] == 0 for j in range(k + 1))
            a2 = any(x & ~low[j] == 0 and low[j] & ~low[k] & ~A == 0 for j in range(k, n + 1))
            g = [pop[low[j] & ~x] + pop[A & low[k] & ~low[j]] for j in range(k + 1)]
            g += [pop[x & ~low[j]] + pop[low[j] & ~low[k] & ~A] for j in range(k, n + 1)]
            assert phi[A][x] == top - min(g) and (phi[A][x] == top) == (a1 or a2), ("Lemma 2(a)", A, x)
            assert phi[A][low[k]] == top, ("Lemma 2(b)", A, k)
            if phi[A][x] == top:
                for B in range(size):
                    if B & low[k] & ~A == 0 and A & ~low[k] & ~B == 0:
                        assert phi[B][x] == pop[B & low[k]], ("Lemma 2(c)", A, B, x)


def G_mask(e, f, n, T):
    """G_ef from its definition; checks Lemma 4(b) for every input on the way.
    Also returns the inputs x with chi_f(k) = 1, ob(k) = 0 and delta(x) = chi_e(k), for Lemma 4(c)."""
    if (e, f) in T.criterion:
        return T.criterion[e, f]
    (p, q, U), (p2, q2, U2), pop, low = e, f, T.pop, T.low
    Le, Re, Lf, Rf = U | 1 << p, U | 1 << q, U2 | 1 << p2, U2 | 1 << q2
    G = C = 0
    for k in range(n + 1):
        G |= T.above[Le][k][pop[Re & ~Lf] + pop[Rf & low[k]]]
    for x in range(1 << n):
        k = pop[x]
        delta = pop[Le & low[k]] - T.phi[Le][x]
        ob = pop[Lf & low[k] & ~Re] + pop[Re & ~low[k] & ~Lf]
        assert delta >= 0
        assert (G >> x & 1) == (delta + ob < (p < k <= q) + (p2 < k <= q2)), ("Lemma 4(b)", e, f, x)
        if p2 < k <= q2 and ob == 0 and delta == (p < k <= q):
            C |= 1 << x
    T.criterion[e, f] = G, C
    return G, C


def check_word(word, n, T, stats):
    pop, low = T.pop, T.low
    info = letters(word, n)
    N = len(word)
    pos = {(p, q): k for k, (p, q, U) in enumerate(info)}
    single = [fail_mask(word, n, (k,), T.W0) for k in range(N)]
    for k, (p, q, U) in enumerate(info):
        L = U | 1 << p
        pred = 0
        for size in range(p + 1, q + 1):
            pred |= T.above[L][size][pop[L & low[size]] - 1]
        assert pred == single[k], ("Lemma 3(a)", word, k)
        stats["single deletions"] += 1

    eps, new, both = {}, {}, {}
    for e, f in combinations(range(N), 2):
        p, q, U = info[e]
        p2, q2, U2 = info[f]
        double, (G, C) = fail_mask(word, n, (e, f), T.W0), G_mask(info[e], info[f], n, T)
        assert double == single[e] | single[f] | G, ("Lemma 3(b)", word, e, f)
        extra = double & ~(single[e] | single[f])
        assert extra == C & ~single[f], ("Lemma 4(c)", word, e, f)
        if extra:  # interacting pair
            Re, Lf = U | 1 << q, U2 | 1 << p2
            assert Re >> p2 & 1 and not Re >> q2 & 1, ("Lemma 5", word, e, f)
            assert Lf >> q & 1 and not Lf >> p & 1, ("Lemma 5", word, e, f)
            stats["interacting"] += 1
        key = frozenset(((p, q), (p2, q2)))
        eps[key] = bin(double).count("1") - bin(single[e]).count("1") - bin(single[f]).count("1")
        new[key], both[key] = extra, bin(single[e] & single[f]).count("1")
        assert eps[key] == bin(extra).count("1") - both[key], ("Lemma 3(c)", word, e, f)
        stats["pairs"] += 1

    def get(u, v):
        key = frozenset((u, v))
        return eps[key], new[key], both[key]

    for a, b, c in combinations(range(n), 3):  # Theorem C4, with the inputs of the proof
        for u, v, gap in (((a, b), (a, c), b - a), ((a, c), (b, c), c - b)):
            e, nw, common = get(u, v)
            assert nw == 0 and e == -common <= -gap, ("C4 negative", word, a, b, c)
        e, nw, common = get((a, b), (b, c))
        assert common == 0 and e > 0, ("C4 positive", word, a, b, c)
        x = low[b] | 1 << (n - 1) if pos[a, b] < pos[b, c] else low[b + 1] & ~1
        assert nw >> x & 1, ("C4 input", word, a, b, c)
        stats["triples"] += 1

    for a, b, c, d in combinations(range(n), 4):  # Theorem C5, with the sides used in the proof
        e1, n1, c1 = get((a, b), (c, d))
        assert e1 == 0 and n1 == 0 and c1 == 0, ("C5 zero", word, a, b, c, d)
        above_ac = info[pos[a, c]][2]
        same_side = (above_ac >> b & 1) == (above_ac >> d & 1)
        for (e, nw, common), side in ((get((a, c), (b, d)), False), (get((a, d), (b, c)), True)):
            assert not nw or same_side == side, ("C5 sides", word, a, b, c, d)
            assert nw or e == -common <= -(c - b), ("C5 negative", word, a, b, c, d)
        stats["4-sets"] += 1
    assert sum(v > 0 for v in eps.values()) <= (n + 1) * n * (n - 1) * (n - 2) // 24, ("C0", word)


def run(n):
    rng, T, stats = random.Random(20261222 + n), Tables(n), Counter()
    if n <= 6:
        words, kind = class_representatives(n), "classes (all)"
        check_lemma2(n, T)
    else:
        words, kind = [random_word(n, rng) for _ in range(300 if n == 7 else 60)], "random words"
    for w in words:
        assert is_reduced_w0(w, n)
        check_word(w, n, T, stats)
    for w in rng.sample(words, min(len(words), 20)):  # the simulator agrees with lib.fails
        for S in ((), (1,), (0, 2)):
            assert bin(fail_mask(w, n, S, T.W0)).count("1") == fails(w, n, S)
    # Lemma 1 from every start time: all classes for n <= 5, a sample above
    sample = words if n <= 5 else rng.sample(words, 6 if n == 6 else 1)
    stats["heights (Lemma 1)"] = sum(
        check_lemma1(w, n, T, range(len(w) + 1) if n <= 6 else (0, 7, 15)) for w in sample)
    return f"n={n}: {len(words)} {kind}; " + ", ".join(f"{v} {k}" for k, v in stats.items())


def check_example():
    """An interacting pair with eps < 0."""
    n, word = 5, (0, 2, 1, 0, 2, 1, 3, 2, 1, 0)
    W0 = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    Fe, Ff, Fef = (fail_mask(word, n, S, W0) for S in ((2,), (7,), (2, 7)))
    assert is_reduced_w0(word, n)
    assert [letters(word, n)[k][:2] for k in (2, 7)] == [(0, 3), (1, 4)]
    assert [bin(F).count("1") for F in (Fe, Ff, Fef)] == [6, 11, 16]
    assert Fef & ~(Fe | Ff) == 1 << 0b10001 | 1 << 0b10010  # the inputs {0,4} and {1,4}


if __name__ == "__main__":
    check_example()
    with Pool(4) as pool:
        for line in pool.imap(run, [6, 8, 7, 5, 4, 3], chunksize=1):
            print(line, flush=True)
    print("ALL CHECKS PASSED")
