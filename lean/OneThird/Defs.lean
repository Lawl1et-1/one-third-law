import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Definitions

Wires are numbered `0, ..., n-1` from top to bottom. A word of length `N` is given by the
comparators `w 0, ..., w (N-1)`; the values `w t` for `t ≥ N` play no role.
A *letter* is a position `t < N`. Letter `t` acts between time `t` and time `t + 1`
(the paper numbers the letters from `1`, here they are numbered from `0`).
-/

namespace OneThird

open Finset

/-- A state assigns a bit to every wire. Only the wires `0, ..., n-1` matter. -/
abbrev State := ℕ → Bool

/-- The comparator `i` puts the minimum on wire `i` and the maximum on wire `i + 1`. -/
def comp (i : ℕ) (y : State) : State := fun j =>
  if j = i then y i && y (i + 1) else if j = i + 1 then y i || y (i + 1) else y j

/-- The input that has a one exactly on the wires in `x`. -/
def input (x : Finset ℕ) : State := fun j => decide (j ∈ x)

/-- The state at time `t` when the letters in `S` are deleted and the input is `x`. -/
def state (w : ℕ → ℕ) (S x : Finset ℕ) : ℕ → State
  | 0 => input x
  | t + 1 => if t ∈ S then state w S x t else comp (w t) (state w S x t)

/-- A state is sorted if it is non-decreasing from top to bottom on the wires `0, ..., n-1`. -/
def Sorted (n : ℕ) (y : State) : Prop := ∀ j < n, ∀ i ≤ j, y i = true → y j = true

instance (n : ℕ) (y : State) : Decidable (Sorted n y) := by unfold Sorted; infer_instance

/-- `F_S`: the inputs whose output is not sorted when the letters in `S` are deleted. -/
def F (n N : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun x => ¬ Sorted n (state w S x N)

/-- `D(S) = |F_S|`. -/
def D (n N : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : ℕ := (F n N w S).card

/-- `ε(e, f) = D({e, f}) - D({e}) - D({f})`. -/
def eps (n N : ℕ) (w : ℕ → ℕ) (e f : ℕ) : ℤ :=
  (D n N w {e, f} : ℤ) - D n N w {e} - D n N w {f}

/-- The pairs of letters, written with the earlier letter first. -/
def pairs (N : ℕ) : Finset (ℕ × ℕ) := (range N ×ˢ range N).filter fun u => u.1 < u.2

/-- The number of synergistic pairs of letters. -/
def syn (n N : ℕ) (w : ℕ → ℕ) : ℕ := ((pairs N).filter fun u => 0 < eps n N w u.1 u.2).card

/-- The entry on each wire at time `t`, when the sequence starts as `0, 1, 2, ...` and each
letter `t` exchanges the entries on the wires `w t` and `w t + 1`. -/
def line (w : ℕ → ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => 1
  | t + 1 => line w t * Equiv.swap (w t) (w t + 1)

/-- `w 0, ..., w (N-1)` is a reduced word of the longest permutation of `n` elements:
the comparators act on the wires `0, ..., n-1`, each letter exchanges two entries of which the
upper one is smaller, and the final sequence is `n-1, ..., 1, 0`. -/
structure IsReduced (n N : ℕ) (w : ℕ → ℕ) : Prop where
  lt : ∀ t < N, w t + 1 < n
  up : ∀ t < N, line w t (w t) < line w t (w t + 1)
  final : ∀ j < n, line w N j = n - 1 - j

end OneThird
