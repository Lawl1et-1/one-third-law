"""Tests Theorems C6 and C7 and Lemmas 6, 9 and 11 on all commutation classes.

Usage: python code/explore_maximizers.py path/to/classes_bfs [n_max]     (default n_max = 7)

For lines x < y < z let o(xyz) = 1 if letter xy comes before letter yz, and 0 otherwise.
A 4-set a < b < c < d is called balanced if o(abc) = o(abd) and o(acd) = o(bcd).
Checked for every class, with the eps values computed by code/classes_bfs.c:

  (i)   a 4-set that contains a pair with eps > 0 is balanced;
  (ii)  syn = C(n+1,4) if and only if o(xyz) depends only on y;
  (iii) every other class has at least n-3 unbalanced 4-sets, and syn <= C(n+1,4) - (n-3);
  (iv)  the classes at the maximum are exactly the 2^(n-2) classes of the words U(p);
  (v)   in these classes, write s(y) for the common value of o(xyz). When letter pq acts,
        the lines above it are the z with p < z < q and s(z) = 1, all z < p if s(p) = 0,
        and all z > q if s(q) = 0;
  (vi)  the bubble word has o = 1 everywhere, and the odd-even word has o(xyz) = y mod 2;
  (vii) Lemma 6 for interacting pairs, by simulation, for n <= 6: if {ac,bd} is interacting, the
        four values o(abc), o(abd), o(acd), o(bcd) are equal, and if {ad,bc} is interacting,
        then o(abc) = o(abd) != o(acd) = o(bcd);
  (viii) Lemma 9: different classes have different functions o;
  (ix)  Lemma 11: o(xyz) depends only on y if and only if the comparators j-1 and j alternate
        in the word for every 1 <= j <= n-2.
"""
import subprocess
import sys
from itertools import combinations
from math import comb
from lib import bubble, normal_form, odd_even, unimodal_perms, unimodal_word
from test_maximizers import alternating, failing


def trace(word, n):
    """Position of each letter xy, set of lines above each crossing, and the function o."""
    seq, t, above = list(range(n)), {}, {}
    for k, i in enumerate(word):
        t[seq[i], seq[i + 1]] = k
        above[seq[i], seq[i + 1]] = set(seq[:i])
        seq[i], seq[i + 1] = seq[i + 1], seq[i]
    return t, above, {(x, y, z): t[x, y] < t[y, z] for x, y, z in combinations(range(n), 3)}


for n in range(4, int(sys.argv[2]) + 1 if len(sys.argv) > 2 else 8):
    N, best = n * (n - 1) // 2, comb(n + 1, 4)
    pairs = {p: r for r, p in enumerate(combinations(range(N), 2))}
    unimodal = {normal_form(unimodal_word(p, n)) for p in unimodal_perms(n - 1)}
    assert all(trace(bubble(n), n)[2].values()), "(vi) bubble"
    assert all(v == (y % 2 == 1) for (x, y, z), v in trace(odd_even(n), n)[2].items()), "(vi) odd-even"
    classes, at_max, positive, balanced_total, fewest, second = 0, set(), 0, 0, None, 0
    orders, interacting = set(), 0
    out = subprocess.run([sys.argv[1], str(n), "dump"], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        left, right = line.split("|")
        word, eps = tuple(map(int, left.split())), list(map(int, right.split()))
        t, above, o = trace(word, n)
        orders.add(tuple(o.values()))
        F = {pq: failing(word, n, (t[pq],)) for pq in t} if n <= 6 else None
        sign = lambda u, v: eps[pairs[min(t[u], t[v]), max(t[u], t[v])]]
        unbalanced = 0
        for a, b, c, d in combinations(range(n), 4):
            balanced = o[a, b, c] == o[a, b, d] and o[a, c, d] == o[b, c, d]
            plus = max(sign((a, b), (c, d)), sign((a, c), (b, d)), sign((a, d), (b, c))) > 0
            assert balanced or not plus, ("(i)", word, a, b, c, d)
            if F:
                values = o[a, b, c], o[a, b, d], o[a, c, d], o[b, c, d]
                for (e, f), wanted in ((((a, c), (b, d)), len(set(values)) == 1),
                                       (((a, d), (b, c)), balanced and values[0] != values[2])):
                    if failing(word, n, (t[e], t[f])) & ~(F[e] | F[f]):
                        assert wanted, ("(vii)", word, e, f)
                        interacting += 1
            unbalanced += not balanced
            positive += plus
            balanced_total += balanced
        syn = sum(e > 0 for e in eps)
        middle_only = all(len({v for (x, y, z), v in o.items() if y == m}) == 1 for m in range(1, n - 1))
        assert middle_only == (syn == best) == (unbalanced == 0), ("(ii)", word)
        assert middle_only == alternating(word, n), ("(ix)", word)
        if middle_only:
            at_max.add(word)
            s = {y: v for (x, y, z), v in o.items()}
            for (p, q), lines in above.items():
                assert lines == {z for z in range(n) if (p < z < q and s[z]) or (z < p and not s[p])
                                 or (z > q and not s[q])}, ("(v)", word, p, q)
        else:
            assert unbalanced >= n - 3 and syn <= best - (n - 3), ("(iii)", word)
            fewest = unbalanced if fewest is None else min(fewest, unbalanced)
            second = max(second, syn)
        classes += 1
    assert at_max == unimodal and len(at_max) == 2 ** (n - 2), "(iv)"
    assert len(orders) == classes, "(viii)"
    print(f"n={n}: {classes} classes; {len(at_max)} at the maximum {best} = the classes U(p); "
          f"next value {second}; fewest unbalanced 4-sets elsewhere {fewest}; "
          f"4-sets: {balanced_total} balanced, {positive} with eps > 0"
          + (f", {interacting} interacting pairs ac,bd or ad,bc" if n <= 6 else ""), flush=True)
