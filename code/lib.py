"""Core library for the one-third law project.

Conventions (0-indexed):
  * n wires; a primitive comparator i acts on wires (i, i+1): min -> i, max -> i+1.
  * A network is a word w = (i_1, ..., i_L) of comparators applied left to right.
  * D(S) = number of 0-1 inputs of length n NOT sorted when the letters at the
    positions in S are deleted.
  * eps(a, b) = D({a,b}) - D({a}) - D({b}).
Inputs are handled with bit-parallelism: wire i holds a 2^n-bit integer whose
bit x is the value of wire i on input x.
"""
import itertools as it
from math import comb

def fails(word, n, skip=()):
    W = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    for k, i in enumerate(word):
        if k in skip:
            continue
        W[i], W[i + 1] = W[i] & W[i + 1], W[i] | W[i + 1]
    bad = 0
    for i in range(n - 1):
        bad |= W[i] & ~W[i + 1]
    return bin(bad).count("1")

def eps_table(word, n):
    """Return {(a,b): eps(a,b)} for all pairs of letter positions a<b."""
    L = len(word)
    d = [fails(word, n, (k,)) for k in range(L)]
    return {(a, b): fails(word, n, (a, b)) - d[a] - d[b]
            for a, b in it.combinations(range(L), 2)}

def counts(word, n):
    """(synergistic, additive, antagonistic) pair counts."""
    e = eps_table(word, n).values()
    return (sum(x > 0 for x in e), sum(x == 0 for x in e), sum(x < 0 for x in e))

def is_reduced_w0(word, n):
    p = list(range(n))
    for i in word:
        if p[i] > p[i + 1]:
            return False
        p[i], p[i + 1] = p[i + 1], p[i]
    return p == list(range(n))[::-1]

def reduced_words(n):
    """All reduced words of w0 in S_n (only for n <= 6 in Python)."""
    out, N = [], n * (n - 1) // 2
    def rec(p, w):
        if len(w) == N:
            out.append(tuple(w)); return
        for i in range(n - 1):
            if p[i] < p[i + 1]:
                p[i], p[i + 1] = p[i + 1], p[i]; w.append(i)
                rec(p, w)
                w.pop(); p[i], p[i + 1] = p[i + 1], p[i]
    rec(list(range(n)), []); return out

def normal_form(word):
    """Lexicographically smallest word in the commutation class."""
    rem, out = list(word), []
    while rem:
        cand = [(rem[k], k) for k in range(len(rem))
                if all(abs(rem[j] - rem[k]) > 1 for j in range(k))]
        v, k = min(cand); out.append(v); rem.pop(k)
    return tuple(out)

def class_representatives(n):
    reps = {}
    for w in reduced_words(n):
        reps.setdefault(normal_form(w), w)
    return list(reps)

def crossings(word, n):
    """Letter k swaps the two values (pseudolines) returned at index k."""
    p, out = list(range(n)), []
    for i in word:
        out.append(frozenset((p[i], p[i + 1]))); p[i], p[i + 1] = p[i + 1], p[i]
    return out

def local_patterns(word, n):
    """Sign patterns of eps per triple of values (3 pairs of crossings sharing a
    value) and per 4-set of values (3 perfect matchings)."""
    E = eps_table(word, n); cr = crossings(word, n)
    idx = {c: k for k, c in enumerate(cr)}
    def s(x, y):
        a, b = sorted((idx[frozenset(x)], idx[frozenset(y)]))
        e = E[(a, b)]; return "+" if e > 0 else "0" if e == 0 else "-"
    tri, quad = {}, {}
    for a, b, c in it.combinations(range(n), 3):
        tri[(a, b, c)] = {"ab,bc": s((a, b), (b, c)), "ab,ac": s((a, b), (a, c)),
                          "ac,bc": s((a, c), (b, c))}
    for a, b, c, d in it.combinations(range(n), 4):
        quad[(a, b, c, d)] = "".join(sorted(s(x, y) for x, y in
                             [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]))
    return tri, quad

def bubble(n):
    return [j for i in range(n - 1) for j in range(n - 1 - i)]

def odd_even(n):
    return [j for r in range(n) for j in range(r % 2, n - 1, 2)]

def unimodal_perms(m):
    out = []
    for p in it.permutations(range(1, m + 1)):
        k = p.index(m)
        if list(p[:k + 1]) == sorted(p[:k + 1]) and list(p[k:]) == sorted(p[k:], reverse=True):
            out.append(p)
    return out

def unimodal_word(p, n):
    """Conjectured maximizer attached to a unimodal permutation p of {1..n-1}:
    rising part -> sweep L-1,...,0 ; falling part -> sweep n-2,...,n-1-L."""
    k, w = p.index(n - 1), []
    for j, L in enumerate(p):
        w += list(range(L - 1, -1, -1)) if j <= k else list(range(n - 2, n - 2 - L, -1))
    return w

def bubble_formula(i, j):
    m = i + j + 1
    return sum(comb(m, r) for r in range(i + 1, m + 1))
