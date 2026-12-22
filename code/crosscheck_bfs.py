"""Cross-checks code/classes_bfs.c against lib.py on n = 3..6.

Usage: python code/crosscheck_bfs.py path/to/classes_bfs        (about 40 s)

For every class, the C program prints its normal form and all the values eps(a,b).
This script checks that the set of classes equals lib.class_representatives(n) and
that every single eps value equals lib.eps_table.
"""
import subprocess
import sys
from lib import class_representatives, eps_table

for n in range(3, 7):
    out = subprocess.run([sys.argv[1], str(n), "dump"], capture_output=True, text=True, check=True).stdout
    seen, values = set(), 0
    for line in out.splitlines():
        left, right = line.split("|")
        word, eps = tuple(map(int, left.split())), list(map(int, right.split()))
        assert eps == list(eps_table(word, n).values()), (n, word)
        seen.add(word)
        values += len(eps)
    reps = set(class_representatives(n))
    assert seen == reps and len(out.splitlines()) == len(reps), n
    print(f"n={n}: {len(seen)} classes and {values} eps values agree with lib.py", flush=True)
