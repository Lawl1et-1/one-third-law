"""Write lean/OneThird/Test.lean: the Lean definitions against code/lib.py.

Usage: python code/lean_tests.py   (then `lake build OneThird.Test` in lean/)
"""
import itertools as it, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib

def lst(v): return "[" + ", ".join(map(str, v)) + "]"

rows = []
for n in (3, 4):
    for wd in lib.reduced_words(n):
        N = len(wd)
        d1 = [lib.fails(wd, n, (k,)) for k in range(N)]
        e = lib.eps_table(wd, n)
        rows.append((n, wd, d1, [e[p] for p in it.combinations(range(N), 2)], lib.counts(wd, n)[0]))
nred = {n: sum(lib.is_reduced_w0(wd, n) for wd in it.product(range(n - 1), repeat=n * (n - 1) // 2))
        for n in (3, 4)}
out = ["import OneThird.Bubble", "",
"/-! Test of the definitions against `code/lib.py`. Written by `code/lean_tests.py`; do not edit. -/", "",
"namespace OneThird.Test", "", "open Finset OneThird", "",
"def word (l : List ℕ) : ℕ → ℕ := fun t => l.getD t 0", "",
"instance (n N : ℕ) (w : ℕ → ℕ) : Decidable (IsReduced n N w) :=",
"  decidable_of_iff ((∀ t < N, w t + 1 < n) ∧ (∀ t < N, line w t (w t) < line w t (w t + 1)) ∧",
"    ∀ j < n, line w N j = n - 1 - j) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩", "",
"/-- `n`, the word, `D` of each letter, `ε` of each pair (lexicographic order), `syn`. -/",
"def data : List (ℕ × List ℕ × List ℕ × List ℤ × ℕ) := ["]
out.append(",\n".join(f"  ({n}, {lst(wd)}, {lst(d1)}, {lst(e)}, {s})" for n, wd, d1, e, s in rows) + "]")
out += ["",
"def check (r : ℕ × List ℕ × List ℕ × List ℤ × ℕ) : Bool :=",
"  let n := r.1; let l := r.2.1; let N := l.length; let w := word l",
"  decide (IsReduced n N w) && (List.range N).map (fun e => D n N w {e}) == r.2.2.1 &&",
"  ((List.range N).flatMap fun e => ((List.range N).filter (e < ·)).map fun f => eps n N w e f)",
"    == r.2.2.2.1 && syn n N w == r.2.2.2.2", "",
"/-- All words of length `N` in the letters `0, ..., m-1`. -/",
"def words (m : ℕ) : ℕ → List (List ℕ)",
"  | 0 => [[]]",
"  | N + 1 => (words m N).flatMap fun l => (List.range m).map (· :: l)", "",
f"#guard data.length == {len(rows)}",
"#guard data.all check"]
for n in (3, 4):
    N = n * (n - 1) // 2
    out.append(f"#guard ((words {n-1} {N}).filter fun l => decide (IsReduced {n} {N} (word l))).length == {nred[n]}")
for n in range(2, 9):
    out.append(f"#guard (List.range {n * (n - 1) // 2}).map (bubble {n}) == {lst(lib.bubble(n))}")
for n in (3, 4):
    out.append(f"#guard syn {n} {n * (n - 1) // 2} (bubble {n}) == {lib.counts(lib.bubble(n), n)[0]}")
out += ["", "end OneThird.Test", ""]
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean", "OneThird", "Test.lean")
open(path, "w", encoding="utf-8", newline="\n").write("\n".join(out))
print("words:", {n: sum(r[0] == n for r in rows) for n in (3, 4)}, "reduced among all words:", nred,
      "syn values:", {n: sorted({r[4] for r in rows if r[0] == n}) for n in (3, 4)})
