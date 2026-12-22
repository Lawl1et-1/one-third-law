"""Quick checks of the main statements in plain Python.
Usage: python3 check_all.py        (about 1 minute)"""
import random
from collections import Counter
from math import comb
from lib import *

print("1. Bubble-sort single-deletion formula D(i,j), n = 3..10")
for n in range(3, 11):
    w, k, ok = bubble(n), 0, True
    for i in range(n - 1):
        for j in range(n - 1 - i):
            ok &= fails(w, n, (k,)) == bubble_formula(i, j); k += 1
    assert ok
print("   OK")

print("2. Third law for bubble and odd-even, n = 3..8")
for n in range(3, 9):
    for f in (bubble, odd_even):
        assert is_reduced_w0(f(n), n)
        assert counts(f(n), n)[:2] == (comb(n + 1, 4), comb(n, 4)), (f.__name__, n)
print("   OK")

print("3. All commutation classes, n = 4..6: local patterns and global bound")
for n in (4, 5, 6):
    reps = class_representatives(n); T = Counter(); Q = Counter(); best = 0
    for w in reps:
        tri, quad = local_patterns(w, n)
        T.update(tuple(sorted(v.items())) for v in tri.values()); Q.update(quad.values())
        best = max(best, counts(w, n)[0])
    print(f"   n={n}: classes={len(reps)}  triple patterns={dict(T)}")
    print(f"          4-set patterns={dict(Q)}  max synergistic={best} = C(n+1,4)={comb(n+1,4)}")

print("4. Unimodal family attains exactly one third, n = 3..8")
for n in range(3, 9):
    ws = [unimodal_word(p, n) for p in unimodal_perms(n - 1)]
    assert all(is_reduced_w0(w, n) for w in ws)
    assert len({normal_form(w) for w in ws}) == 2 ** (n - 2)
    if n <= 8:
        assert all(counts(w, n)[0] == comb(n + 1, 4) for w in ws)
print("   OK")

print("5. Random reduced words, n = 7 (100 words): local lemmas")
random.seed(1)
def random_word(n):
    p, w = list(range(n)), []
    while len(w) < n * (n - 1) // 2:
        i = random.choice([i for i in range(n - 1) if p[i] < p[i + 1]])
        p[i], p[i + 1] = p[i + 1], p[i]; w.append(i)
    return w
bad = 0
for _ in range(100):
    tri, quad = local_patterns(random_word(7), 7)
    bad += any(v != {"ab,bc": "+", "ab,ac": "-", "ac,bc": "-"} for v in tri.values())
    bad += any(q.count("+") > 1 for q in quad.values())
print("   violations:", bad)
