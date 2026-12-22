import OneThird.Lines

/-!
# Heights and Lemma 1

The height `ht y m` is the number of ones on the top `m` wires. A comparator changes the heights
by a max-plus rule, and Lemma 1 (`height_formula`) solves this rule for any run of letters.
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-- The number of ones on the wires `0, ..., m-1`. -/
def ht (y : State) (m : ℕ) : ℤ := ∑ j ∈ range m, if y j = true then 1 else 0

@[simp] lemma ht_zero (y : State) : ht y 0 = 0 := by simp [ht]

lemma ht_succ (y : State) (m : ℕ) : ht y (m + 1) = ht y m + if y m = true then 1 else 0 :=
  sum_range_succ _ _

lemma ht_congr {y z : State} {m : ℕ} (h : ∀ j < m, y j = z j) : ht y m = ht z m :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

/-- (H0) -/
lemma ht_mono (y : State) {j m : ℕ} (h : j ≤ m) : ht y j ≤ ht y m := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [ht_succ]; split_ifs <;> omega

/-- (H0) -/
lemma ht_le_add (y : State) {j m : ℕ} (h : j ≤ m) : ht y m ≤ ht y j + (m - j) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [ht_succ]; push_cast; split_ifs <;> omega

lemma ht_nonneg (y : State) (m : ℕ) : 0 ≤ ht y m := by
  simpa using ht_mono y (Nat.zero_le m)

lemma comp_ne {i j : ℕ} (y : State) (h1 : j ≠ i) (h2 : j ≠ i + 1) : comp i y j = y j := by
  simp [comp, h1, h2]

/-- (H1), the heights that do not change. -/
lemma ht_comp_ne (i : ℕ) (y : State) {m : ℕ} (hm : m ≠ i + 1) : ht (comp i y) m = ht y m := by
  have low : ∀ m ≤ i, ht (comp i y) m = ht y m := fun m hm => by
    refine ht_congr fun j hj => ?_
    exact comp_ne y (by omega) (by omega)
  rcases Nat.lt_or_ge m (i + 1) with h | h
  · exact low m (by omega)
  · have h : i + 2 ≤ m := by omega
    induction m, h using Nat.le_induction with
    | base =>
      rw [ht_succ, ht_succ, ht_succ, ht_succ, low i le_rfl]
      cases h1 : y i <;> cases h2 : y (i + 1) <;> simp [comp, h1, h2]
    | succ m hm' ih =>
      rw [ht_succ, ht_succ, ih (by omega) (by omega), comp_ne y (by omega) (by omega)]

/-- (H1), the height that changes. -/
lemma ht_comp_eq (i : ℕ) (y : State) :
    ht (comp i y) (i + 1) = max (ht y i) (ht y (i + 2) - 1) := by
  rw [ht_succ, ht_comp_ne i y (by omega), ht_succ, ht_succ]
  cases h1 : y i <;> cases h2 : y (i + 1) <;> simp [comp, h1, h2]

/-- (H2) -/
lemma ht_comp_le (i : ℕ) (y : State) (m : ℕ) : ht (comp i y) m ≤ ht y m := by
  by_cases h : m = i + 1
  · subst h
    have h1 := ht_mono y (Nat.le_succ i)
    have h2 := ht_le_add y (Nat.le_succ (i + 1))
    simp only [Nat.succ_eq_add_one] at h1 h2
    push_cast at h2
    rw [ht_comp_eq]
    exact max_le h1 (by linarith)
  · rw [ht_comp_ne i y h]

/-- (H3): a state is sorted if and only if its heights are `max 0 (m + k - n)`. -/
lemma sorted_iff (n : ℕ) (y : State) :
    Sorted n y ↔ ∀ m ≤ n, ht y m = max 0 (m + ht y n - n) := by
  constructor
  · intro h m hm
    have h0 := ht_nonneg y m
    have h1 := ht_le_add y hm
    refine le_antisymm ?_ (max_le h0 (by linarith))
    by_cases hz : ht y m = 0
    · rw [hz]; exact le_max_left _ _
    · refine le_max_of_le_right ?_
      have : ∃ i < m, y i = true := by
        by_contra hcon
        push Not at hcon
        apply hz
        exact sum_eq_zero fun j hj => by simp [hcon j (mem_range.1 hj)]
      obtain ⟨i, hi, hy⟩ := this
      have key : ∀ l, m ≤ l → l ≤ n → ht y l = ht y m + (l - m) := by
        intro l hl
        induction l, hl using Nat.le_induction with
        | base => simp
        | succ l hl ih =>
          intro hln
          rw [ht_succ, ih (by omega), ite_eq_left (h l (by omega) i (by omega) hy)]
          push_cast; ring
      have := key n hm le_rfl
      linarith
  · intro h j hj i hij hy
    by_contra hcon
    have hne : i ≠ j := fun e => hcon (e ▸ hy)
    have h1 : 1 ≤ ht y (i + 1) := by
      rw [ht_succ, ite_eq_left hy]; have := ht_nonneg y i; omega
    have h2 := h (i + 1) (by omega)
    have h3 := h j (by omega)
    have h4 := h (j + 1) (by omega)
    rw [ht_succ, ite_eq_right hcon] at h4
    push_cast at h2 h4
    omega

/-! ### Maxima over `0 ≤ j ≤ n` -/

/-- The maximum of `f j` over `0 ≤ j ≤ n`. -/
def mx (n : ℕ) (f : ℕ → ℤ) : ℤ := (range (n + 1)).sup' ⟨0, by simp⟩ f

lemma le_mx {f : ℕ → ℤ} {j : ℕ} (hj : j ≤ n) : f j ≤ mx n f :=
  le_sup' f (mem_range.2 (by omega))

lemma exists_mx (n : ℕ) (f : ℕ → ℤ) : ∃ j ≤ n, mx n f = f j := by
  obtain ⟨j, hj, h⟩ := exists_mem_eq_sup' (s := range (n + 1)) ⟨0, by simp⟩ f
  exact ⟨j, by have := mem_range.1 hj; omega, h⟩

lemma mx_eq {f : ℕ → ℤ} {h : ℤ} (h1 : ∀ j ≤ n, f j ≤ h) (h2 : ∃ j ≤ n, h ≤ f j) :
    mx n f = h := by
  obtain ⟨i, hi, e⟩ := exists_mx n f
  obtain ⟨j, hj, h2⟩ := h2
  exact le_antisymm (e ▸ h1 i hi) (h2.trans (le_mx hj))

/-! ### Lemma 1 -/

/-- The state after `k` more letters, none deleted, starting from the state `y` at time `s`. -/
def evo (w : ℕ → ℕ) (y : State) (s : ℕ) : ℕ → State
  | 0 => y
  | k + 1 => comp (w (s + k)) (evo w y s k)

lemma state_add {S x : Finset ℕ} {s k : ℕ} (h : ∀ t, s ≤ t → t < s + k → t ∉ S) :
    state w S x (s + k) = evo w (state w S x s) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, state, ite_eq_right (h _ (by omega) (by omega)),
      ih fun t h1 h2 => h t h1 (by omega), evo]

/-- The counting step in the proof of Lemma 1. -/
lemma card_step {Q B : Finset ℕ} {p q : ℕ} (hpq : p ≠ q) (hp : p ∉ B) (hq : q ∉ B)
    (h : q ∈ Q → p ∈ Q) :
    (Q \ insert q B).card ≤ (Q \ B).card ∧
    (Q \ insert q B).card ≤ (Q \ insert q (insert p B)).card + 1 ∧
    ((Q \ insert q B).card = (Q \ B).card ∨
      (Q \ insert q B).card = (Q \ insert q (insert p B)).card + 1) := by
  simp only [sdiff_insert]
  by_cases h1 : q ∈ Q
  · have h2 := h h1
    have a1 : q ∈ Q \ B := mem_sdiff.2 ⟨h1, hq⟩
    have a2 : p ∈ Q \ B := mem_sdiff.2 ⟨h2, hp⟩
    have a3 : q ∈ (Q \ B).erase p := mem_erase.2 ⟨hpq.symm, a1⟩
    have c1 := card_erase_add_one a1
    have c2 := card_erase_add_one a2
    have c3 := card_erase_add_one a3
    omega
  · have a1 : q ∉ Q \ B := fun h => h1 (mem_sdiff.1 h).1
    have a3 : q ∉ (Q \ B).erase p := fun h => a1 (mem_of_mem_erase h)
    rw [erase_eq_of_notMem a1, erase_eq_of_notMem a3]
    have := card_erase_le (s := Q \ B) (a := p)
    have := pred_card_le_card_erase (s := Q \ B) (a := p)
    omega

lemma card_A_sdiff (j m t : ℕ) : ((A w j t \ A w m t).card : ℤ) = max 0 ((j : ℤ) - m) := by
  rcases le_total j m with h | h
  · rw [sdiff_eq_empty_iff_subset.2 (A_mono h t)]; simp; omega
  · rw [card_sdiff_of_subset (A_mono h t), card_A, card_A]; omega

/-- **Lemma 1** (height formula). Start from an arbitrary state `y` at time `s` and apply the
letters `s, ..., s + k - 1`. -/
theorem height_formula (hw : IsReduced n N w) (y : State) (s : ℕ) {k : ℕ} (hk : s + k ≤ N)
    {m : ℕ} (hm : m ≤ n) :
    ht (evo w y s k) m = mx n fun j => ht y j - (A w j s \ A w m (s + k)).card := by
  induction k generalizing m with
  | zero =>
    symm
    refine mx_eq (fun j _ => ?_) ⟨m, hm, ?_⟩
    · rw [add_zero, card_A_sdiff, evo]
      rcases le_total j m with h | h
      · have := ht_mono y h
        have := le_max_left 0 ((j : ℤ) - m)
        linarith
      · have := ht_le_add y h
        have := le_max_right 0 ((j : ℤ) - m)
        linarith
    · simp [evo]
  | succ k ih =>
    have ih := @ih (by omega)
    have hlt := hw.lt (s + k) (by omega)
    rw [evo]
    by_cases h : m = w (s + k) + 1
    · subst h
      have hR : A w (w (s + k) + 1) (s + (k + 1))
          = insert (hi w (s + k)) (A w (w (s + k)) (s + k)) := R_eq (s + k)
      rw [ht_comp_eq, ih (by omega), ih (by omega), hR, A_two]
      have key := fun j => card_step (Q := A w j s) (hw.lo_lt_hi (t := s + k) (by omega)).ne
        (lo_notMem_A _) (hi_notMem_A _) (fun h => by
          rw [mem_A] at h ⊢
          have := hw.not_inv (t := s + k) (s := s) (by omega) (by omega)
          omega)
      symm
      apply mx_eq
      · intro j hj
        obtain ⟨-, -, h3 | h3⟩ := key j
        · rw [h3]; exact le_max_of_le_left (le_mx (f := fun j => ht y j - _) hj)
        · refine le_max_of_le_right ?_
          have := le_mx (f := fun j => ht y j - (A w j s \ insert (hi w (s + k))
            (insert (lo w (s + k)) (A w (w (s + k)) (s + k)))).card) hj
          rw [h3]; push_cast; linarith
      · rcases le_total (mx n fun j => ht y j - (A w j s \ A w (w (s + k)) (s + k)).card)
          ((mx n fun j => ht y j - (A w j s \ insert (hi w (s + k))
            (insert (lo w (s + k)) (A w (w (s + k)) (s + k)))).card) - 1) with h | h
        · rw [max_eq_right h]
          obtain ⟨j, hj, e⟩ := exists_mx n fun j => ht y j - (A w j s \ insert (hi w (s + k))
            (insert (lo w (s + k)) (A w (w (s + k)) (s + k)))).card
          refine ⟨j, hj, ?_⟩
          rw [e]
          have := (key j).2.1
          zify at this; linarith
        · rw [max_eq_left h]
          obtain ⟨j, hj, e⟩ := exists_mx n fun j =>
            ht y j - (A w j s \ A w (w (s + k)) (s + k)).card
          refine ⟨j, hj, ?_⟩
          rw [e]
          have := (key j).1
          zify at this; linarith
    · rw [ht_comp_ne _ _ h, ih hm, ← add_assoc, A_succ_ne h]

/-- The propagation principle: if two states at time `s` differ only in the height `r`, where
the second one is larger, then this is how the heights differ later. -/
lemma propagate (hw : IsReduced n N w) {y z : State} {s k r : ℕ} (hk : s + k ≤ N) (hr : r ≤ n)
    (h1 : ∀ j ≤ n, j ≠ r → ht z j = ht y j) (h2 : ht y r ≤ ht z r) {m : ℕ} (hm : m ≤ n) :
    ht (evo w z s k) m
      = max (ht (evo w y s k) m) (ht z r - (A w r s \ A w m (s + k)).card) := by
  rw [height_formula hw z s hk hm, height_formula hw y s hk hm]
  apply mx_eq
  · intro j hj
    by_cases h : j = r
    · subst h; exact le_max_right _ _
    · rw [h1 j hj h]
      exact le_max_of_le_left (le_mx (f := fun j => ht y j - (A w j s \ A w m (s + k)).card) hj)
  · rcases le_total (mx n fun j => ht y j - (A w j s \ A w m (s + k)).card)
      (ht z r - (A w r s \ A w m (s + k)).card) with h | h
    · exact ⟨r, hr, by rw [max_eq_right h]⟩
    · rw [max_eq_left h]
      obtain ⟨j, hj, e⟩ := exists_mx n fun j => ht y j - (A w j s \ A w m (s + k)).card
      refine ⟨j, hj, ?_⟩
      rw [e]
      by_cases h : j = r
      · subst h; linarith
      · rw [h1 j hj h]

end OneThird
