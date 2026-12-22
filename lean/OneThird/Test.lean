import OneThird.Bubble

/-! Test of the definitions against `code/lib.py`. Written by `code/lean_tests.py`; do not edit. -/

namespace OneThird.Test

open Finset OneThird

def word (l : List ℕ) : ℕ → ℕ := fun t => l.getD t 0

instance (n N : ℕ) (w : ℕ → ℕ) : Decidable (IsReduced n N w) :=
  decidable_of_iff ((∀ t < N, w t + 1 < n) ∧ (∀ t < N, line w t (w t) < line w t (w t + 1)) ∧
    ∀ j < n, line w N j = n - 1 - j) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- `n`, the word, `D` of each letter, `ε` of each pair (lexicographic order), `syn`. -/
def data : List (ℕ × List ℕ × List ℕ × List ℤ × ℕ) := [
  (3, [0, 1, 0], [1, 3, 1], [-1, 1, -1], 1),
  (3, [1, 0, 1], [1, 3, 1], [-1, 1, -1], 1),
  (4, [0, 1, 0, 2, 1, 0], [1, 3, 1, 7, 4, 1], [-1, 2, -1, 1, 0, -1, -3, 2, 1, -1, -1, 1, -4, -1, -1], 5),
  (4, [0, 1, 2, 0, 1, 0], [1, 3, 7, 1, 4, 1], [-1, -1, 2, 1, 0, -3, -1, 2, 1, -1, -4, -1, -1, 1, -1], 5),
  (4, [0, 1, 2, 1, 0, 1], [1, 3, 7, 1, 3, 1], [-1, -1, 0, 3, 2, -3, 1, -1, -1, -1, -2, -1, -1, 2, -1], 4),
  (4, [0, 2, 1, 0, 2, 1], [1, 1, 5, 3, 3, 1], [0, -1, 3, -1, 2, -1, -1, 3, 2, -3, -3, 3, -1, -1, -1], 5),
  (4, [0, 2, 1, 2, 0, 1], [1, 1, 5, 3, 3, 1], [0, -1, -1, 3, 2, -1, 3, -1, 2, -3, -3, 3, -1, -1, -1], 5),
  (4, [1, 0, 1, 2, 1, 0], [1, 4, 1, 7, 4, 1], [-1, 1, -1, -1, 1, -1, -3, -2, 2, -1, 1, 0, -4, -1, -1], 4),
  (4, [1, 0, 2, 1, 0, 2], [1, 4, 4, 6, 1, 1], [-1, -1, 2, 1, 1, -2, -4, 2, -1, -4, -1, 2, -1, -1, 0], 5),
  (4, [1, 0, 2, 1, 2, 0], [1, 4, 4, 6, 1, 1], [-1, -1, 2, 1, 1, -2, -4, -1, 2, -4, 2, -1, -1, -1, 0], 5),
  (4, [1, 2, 0, 1, 0, 2], [1, 4, 4, 6, 1, 1], [-1, -1, 2, 1, 1, -2, -4, -1, 2, -4, 2, -1, -1, -1, 0], 5),
  (4, [1, 2, 0, 1, 2, 0], [1, 4, 4, 6, 1, 1], [-1, -1, 2, 1, 1, -2, -4, 2, -1, -4, -1, 2, -1, -1, 0], 5),
  (4, [1, 2, 1, 0, 1, 2], [1, 4, 1, 7, 4, 1], [-1, 1, -1, -1, 1, -1, -3, -2, 2, -1, 1, 0, -4, -1, -1], 4),
  (4, [2, 0, 1, 0, 2, 1], [1, 1, 5, 3, 3, 1], [0, -1, -1, 3, 2, -1, 3, -1, 2, -3, -3, 3, -1, -1, -1], 5),
  (4, [2, 0, 1, 2, 0, 1], [1, 1, 5, 3, 3, 1], [0, -1, 3, -1, 2, -1, -1, 3, 2, -3, -3, 3, -1, -1, -1], 5),
  (4, [2, 1, 0, 1, 2, 1], [1, 3, 7, 1, 3, 1], [-1, -1, 0, 3, 2, -3, 1, -1, -1, -1, -2, -1, -1, 2, -1], 4),
  (4, [2, 1, 0, 2, 1, 2], [1, 3, 7, 1, 4, 1], [-1, -1, 2, 1, 0, -3, -1, 2, 1, -1, -4, -1, -1, 1, -1], 5),
  (4, [2, 1, 2, 0, 1, 2], [1, 3, 1, 7, 4, 1], [-1, 2, -1, 1, 0, -1, -3, 2, 1, -1, -1, 1, -4, -1, -1], 5)]

def check (r : ℕ × List ℕ × List ℕ × List ℤ × ℕ) : Bool :=
  let n := r.1; let l := r.2.1; let N := l.length; let w := word l
  decide (IsReduced n N w) && (List.range N).map (fun e => D n N w {e}) == r.2.2.1 &&
  ((List.range N).flatMap fun e => ((List.range N).filter (e < ·)).map fun f => eps n N w e f)
    == r.2.2.2.1 && syn n N w == r.2.2.2.2

/-- All words of length `N` in the letters `0, ..., m-1`. -/
def words (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | N + 1 => (words m N).flatMap fun l => (List.range m).map (· :: l)

#guard data.length == 18
#guard data.all check
#guard ((words 2 3).filter fun l => decide (IsReduced 3 3 (word l))).length == 2
#guard ((words 3 6).filter fun l => decide (IsReduced 4 6 (word l))).length == 16
#guard (List.range 1).map (bubble 2) == [0]
#guard (List.range 3).map (bubble 3) == [0, 1, 0]
#guard (List.range 6).map (bubble 4) == [0, 1, 2, 0, 1, 0]
#guard (List.range 10).map (bubble 5) == [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
#guard (List.range 15).map (bubble 6) == [0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
#guard (List.range 21).map (bubble 7) == [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
#guard (List.range 28).map (bubble 8) == [0, 1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
#guard syn 3 3 (bubble 3) == 1
#guard syn 4 6 (bubble 4) == 5

end OneThird.Test
