"""Lemma 1 is one row of the published min-plus formula for the Demazure product.

Usage: python code/test_min_plus.py

For permutations al, be of {1, ..., n} let s_al(a, b) = number of l >= b with al(l) < a. The published formula is
    s_(al * be)(a, b) = min over l of ( s_al(a, l) + s_be(l, b) ),                                              (M)
where * is the Demazure product (Tiskin; Chan-Pflueger; Pflueger, arXiv:2206.14227; Defant, arXiv:2505.15630).

For every reduced word of w0 (n = 3, 4) and 60 random ones (n = 5), all 0 <= s <= t <= N and all 0-1 states y
with k ones, the script takes a random permutation al with al(l) <= k exactly where y has a one, and checks
  1. (M) for all a and b, where al * be is computed letter by letter;
  2. the 0-1 state after the letters s+1, ..., t is the one that marks the entries <= k of al * be;
  3. row a = k+1 of (M) is Lemma 1, term by term.
"""
import random
from itertools import product

from lib import reduced_words


def s(al, a, b):
    return sum(al[l - 1] < a for l in range(b, len(al) + 1))


random.seed(1)
total = 0
for n in (3, 4, 5):
    words = reduced_words(n)
    if len(words) > 60:
        words = random.sample(words, 60)
    states = 0
    for w in words:
        lines = [list(range(n))]                               # lines[t] = the lines from top to bottom at time t
        for i in w:
            q = lines[-1][:]
            q[i], q[i + 1] = q[i + 1], q[i]
            lines.append(q)
        for s0 in range(len(w) + 1):
            be = list(range(1, n + 1))                         # product of the letters s0+1, ..., t
            for t in range(s0, len(w) + 1):
                if t > s0:
                    i = w[t - 1]
                    be[i], be[i + 1] = be[i + 1], be[i]
                lost = [[len(set(lines[s0][:j]) - set(lines[t][:m])) for m in range(n + 1)] for j in range(n + 1)]
                for y in product((0, 1), repeat=n):
                    k = sum(y)
                    small, large = random.sample(range(1, k + 1), k), random.sample(range(k + 1, n + 1), n - k)
                    al = [small.pop() if one else large.pop() for one in y]
                    pr, y2 = al[:], list(y)
                    for i in w[s0:t]:
                        if pr[i] < pr[i + 1]:
                            pr[i], pr[i + 1] = pr[i + 1], pr[i]
                        y2[i], y2[i + 1] = min(y2[i], y2[i + 1]), max(y2[i], y2[i + 1])
                    for a in range(1, n + 2):                                                     # 1
                        for b in range(1, n + 2):
                            assert s(pr, a, b) == min(s(al, a, l) + s(be, l, b) for l in range(1, n + 2))
                    assert y2 == [int(v <= k) for v in pr]                                        # 2
                    for m in range(n + 1):                                                        # 3
                        assert sum(y2[:m]) == k - s(pr, k + 1, m + 1)
                        for j in range(n + 1):
                            assert sum(y[:j]) == k - s(al, k + 1, j + 1) and lost[j][m] == s(be, j + 1, m + 1)
                        assert sum(y2[:m]) == max(sum(y[:j]) - lost[j][m] for j in range(n + 1))
                    states += 1
    total += states
    print(f"n = {n}: {len(words)} words, {states} triples (s, t, y), OK")
print(total, "triples in total")
