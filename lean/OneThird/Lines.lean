import OneThird.Defs

/-!
# Lines

The entries of the sequence are called lines. This file proves fact (R): each pair of lines
`p < q` is exchanged by exactly one letter, `p` is above `q` up to this letter and below it
afterwards. It also gives the length `N = n.choose 2`.
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-- The wire on which line `z` is at time `t`. -/
def pos (w : ℕ → ℕ) (t z : ℕ) : ℕ := (line w t).symm z

/-- The smaller line exchanged by letter `t`. -/
def lo (w : ℕ → ℕ) (t : ℕ) : ℕ := line w t (w t)

/-- The larger line exchanged by letter `t`. -/
def hi (w : ℕ → ℕ) (t : ℕ) : ℕ := line w t (w t + 1)

@[simp] lemma pos_zero (z : ℕ) : pos w 0 z = z := rfl

lemma pos_succ (t z : ℕ) :
    pos w (t + 1) z = Equiv.swap (w t) (w t + 1) (pos w t z) := by
  simp only [pos, line, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]

lemma pos_succ' (t z : ℕ) :
    pos w (t + 1) z = if pos w t z = w t then w t + 1
      else if pos w t z = w t + 1 then w t else pos w t z := by
  rw [pos_succ, Equiv.swap_apply_def]

lemma pos_inj {t y z : ℕ} : pos w t y = pos w t z ↔ y = z := (line w t).symm.injective.eq_iff

@[simp] lemma pos_line (t i : ℕ) : pos w t (line w t i) = i := (line w t).symm_apply_apply i

@[simp] lemma line_pos (t z : ℕ) : line w t (pos w t z) = z := (line w t).apply_symm_apply z

@[simp] lemma pos_lo (t : ℕ) : pos w t (lo w t) = w t := pos_line _ _

@[simp] lemma pos_hi (t : ℕ) : pos w t (hi w t) = w t + 1 := pos_line _ _

lemma pos_succ_lo (t : ℕ) : pos w (t + 1) (lo w t) = w t + 1 := by simp [pos_succ']

lemma pos_succ_hi (t : ℕ) : pos w (t + 1) (hi w t) = w t := by simp [pos_succ']

lemma eq_lo {t z : ℕ} (h : pos w t z = w t) : z = lo w t := by
  rw [← pos_inj (w := w) (t := t), h, pos_lo]

lemma eq_hi {t z : ℕ} (h : pos w t z = w t + 1) : z = hi w t := by
  rw [← pos_inj (w := w) (t := t), h, pos_hi]

namespace IsReduced

variable (hw : IsReduced n N w)
include hw

lemma lo_lt_hi {t : ℕ} (ht : t < N) : lo w t < hi w t := hw.up t ht

lemma pos_lt {t : ℕ} (ht : t ≤ N) {z : ℕ} : pos w t z < n ↔ z < n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih (by omega), pos_succ']
    have := hw.lt t (by omega)
    split_ifs <;> omega

lemma hi_lt {t : ℕ} (ht : t < N) : hi w t < n := by
  rw [← hw.pos_lt ht.le, pos_hi]; exact hw.lt t ht

lemma pos_final {z : ℕ} (hz : z < n) : pos w N z = n - 1 - z := by
  have h := hw.final (n - 1 - z) (by omega)
  have : z = line w N (n - 1 - z) := by omega
  conv_lhs => rw [this]
  exact pos_line _ _

/-- Once the larger of two lines is above the smaller one, it stays above. -/
lemma inv_mono {a b : ℕ} (hab : a < b) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N)
    (h : pos w s b < pos w s a) : pos w t b < pos w t a := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    have ih := ih (by omega)
    have hup := hw.lo_lt_hi (t := t) (by omega)
    by_cases h1 : pos w t b = w t ∧ pos w t a = w t + 1
    · have := eq_lo h1.1
      have := eq_hi h1.2
      omega
    · rw [pos_succ', pos_succ']
      split_ifs <;> omega

lemma inv_succ {t : ℕ} (ht : t < N) {s : ℕ} (hs : t < s) (hsN : s ≤ N) :
    pos w s (hi w t) < pos w s (lo w t) := by
  refine hw.inv_mono (hw.lo_lt_hi ht) (Nat.succ_le_of_lt hs) hsN ?_
  rw [Nat.succ_eq_add_one, pos_succ_lo, pos_succ_hi]; omega

lemma not_inv {t : ℕ} (ht : t < N) {s : ℕ} (hs : s ≤ t) :
    pos w s (lo w t) < pos w s (hi w t) := by
  by_contra h
  have hne : pos w s (lo w t) ≠ pos w s (hi w t) := by
    rw [Ne, pos_inj]; exact (hw.lo_lt_hi ht).ne
  have := hw.inv_mono (hw.lo_lt_hi ht) hs ht.le (by omega)
  simp at this

/-- Fact (R), uniqueness. -/
lemma letter_unique {e f : ℕ} (he : e < N) (hf : f < N) (h1 : lo w e = lo w f)
    (h2 : hi w e = hi w f) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · have a := hw.inv_succ he h hf.le
    have b := hw.not_inv hf le_rfl
    rw [h1, h2] at a; omega
  · exact h
  · have a := hw.inv_succ hf h he.le
    have b := hw.not_inv he le_rfl
    rw [h1, h2] at b; omega

/-- Fact (R), existence. -/
lemma exists_letter {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∃ e < N, lo w e = a ∧ hi w e = b := by
  have hN : pos w N b < pos w N a := by
    rw [hw.pos_final hb, hw.pos_final (by omega)]; omega
  classical
  have hex : ∃ t, pos w t b < pos w t a := ⟨N, hN⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ N := Nat.find_min' hex hN
  have h3 : ∀ m < Nat.find hex, ¬ pos w m b < pos w m a := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = t at *
  cases t with
  | zero => simp at h1; omega
  | succ t =>
    have h4 := h3 t (by omega)
    have hne : pos w t a ≠ pos w t b := by rw [Ne, pos_inj]; omega
    rw [pos_succ', pos_succ'] at h1
    have : pos w t a = w t ∧ pos w t b = w t + 1 := by
      split_ifs at h1 <;> omega
    exact ⟨t, by omega, (eq_lo this.1).symm, (eq_hi this.2).symm⟩

/-- Fact (R) in one statement: for lines `a < b` there is a letter `e` that exchanges them, and
`b` is above `a` exactly at the times after `e`. -/
lemma crossing {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∃ e < N, lo w e = a ∧ hi w e = b ∧ ∀ t ≤ N, (pos w t b < pos w t a ↔ e < t) := by
  obtain ⟨e, he, rfl, rfl⟩ := hw.exists_letter hab hb
  refine ⟨e, he, rfl, rfl, fun t ht => ⟨fun h => ?_, fun h => hw.inv_succ he h ht⟩⟩
  by_contra h'
  have := hw.not_inv he (s := t) (by omega)
  omega

/-- The length of a reduced word of the longest permutation. -/
lemma length_eq : N = n.choose 2 := by
  have : (range N).card = (powersetCard 2 (range n)).card := by
    refine card_bij (fun e _ => {lo w e, hi w e}) ?_ ?_ ?_
    · intro e he
      have he := mem_range.1 he
      have h1 := hw.lo_lt_hi he
      have h2 := hw.hi_lt he
      rw [mem_powersetCard]
      refine ⟨?_, card_pair h1.ne⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [mem_range]; omega
    · intro e he f hf h
      have he := mem_range.1 he
      have hf := mem_range.1 hf
      have h1 := hw.lo_lt_hi he
      have h2 := hw.lo_lt_hi hf
      have a1 : lo w e ∈ ({lo w f, hi w f} : Finset ℕ) := h ▸ mem_insert_self _ _
      have a2 : hi w e ∈ ({lo w f, hi w f} : Finset ℕ) :=
        h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at a1 a2
      exact hw.letter_unique he hf (by omega) (by omega)
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs.2
      have ha : a < n := mem_range.1 (hs.1 (by simp))
      have hb : b < n := mem_range.1 (hs.1 (by simp))
      rcases lt_or_gt_of_ne hab with h | h
      · obtain ⟨e, he, rfl, rfl⟩ := hw.exists_letter h hb
        exact ⟨e, mem_range.2 he, rfl⟩
      · obtain ⟨e, he, rfl, rfl⟩ := hw.exists_letter h ha
        exact ⟨e, mem_range.2 he, pair_comm _ _⟩
  simpa using this

end IsReduced

/-! ### The set of lines on the top `m` wires -/

/-- `A_m(t)`: the lines on the wires `0, ..., m-1` at time `t`. -/
def A (w : ℕ → ℕ) (m t : ℕ) : Finset ℕ := (range m).map (line w t).toEmbedding

lemma mem_A {m t z : ℕ} : z ∈ A w m t ↔ pos w t z < m := by
  simp only [A, mem_map_equiv, mem_range, pos]

@[simp] lemma card_A (m t : ℕ) : (A w m t).card = m := by simp [A]

lemma A_succ_ne {m t : ℕ} (h : m ≠ w t + 1) : A w m (t + 1) = A w m t := by
  ext z
  rw [mem_A, mem_A, pos_succ']
  split_ifs <;> omega

lemma A_mono {j m : ℕ} (h : j ≤ m) (t : ℕ) : A w j t ⊆ A w m t := by
  intro z; rw [mem_A, mem_A]; omega

/-- The lines above the gap of letter `e`, just before `e`. -/
def L (w : ℕ → ℕ) (e : ℕ) : Finset ℕ := A w (w e + 1) e

/-- The lines above the gap of letter `e`, just after `e`. -/
def R (w : ℕ → ℕ) (e : ℕ) : Finset ℕ := A w (w e + 1) (e + 1)

lemma lo_notMem_A (e : ℕ) : lo w e ∉ A w (w e) e := by rw [mem_A, pos_lo]; omega

lemma hi_notMem_A (e : ℕ) : hi w e ∉ A w (w e) e := by rw [mem_A, pos_hi]; omega

lemma L_eq (e : ℕ) : L w e = insert (lo w e) (A w (w e) e) := by
  ext z
  rw [L, mem_insert, mem_A, mem_A]
  constructor
  · intro h
    by_cases h' : pos w e z = w e
    · exact Or.inl (eq_lo h')
    · right; omega
  · rintro (rfl | h)
    · rw [pos_lo]; omega
    · omega

lemma R_eq (e : ℕ) : R w e = insert (hi w e) (A w (w e) e) := by
  ext z
  rw [R, mem_insert, mem_A, mem_A, pos_succ']
  constructor
  · intro h
    by_cases h' : pos w e z = w e + 1
    · exact Or.inl (eq_hi h')
    · right; split_ifs at h <;> omega
  · rintro (rfl | h)
    · rw [pos_hi]; simp
    · split_ifs <;> omega

lemma A_two (e : ℕ) : A w (w e + 2) e = insert (hi w e) (insert (lo w e) (A w (w e) e)) := by
  ext z
  rw [mem_insert, mem_insert, mem_A, mem_A]
  constructor
  · intro h
    by_cases h1 : pos w e z = w e
    · exact Or.inr (Or.inl (eq_lo h1))
    · by_cases h2 : pos w e z = w e + 1
      · exact Or.inl (eq_hi h2)
      · right; right; omega
  · rintro (rfl | rfl | h)
    · rw [pos_hi]; omega
    · rw [pos_lo]; omega
    · omega

end OneThird
