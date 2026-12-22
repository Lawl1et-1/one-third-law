import OneThird.Heights

/-!
# The function `φ`: Lemma 2 and Corollary 1
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-- `φ_B(x) = max_{0 ≤ j ≤ n} (|x ∩ [j]| - |[j] \ B|)`. -/
def phi (n : ℕ) (B x : Finset ℕ) : ℤ :=
  mx n fun j => ((x ∩ range j).card : ℤ) - (range j \ B).card

/-- `g_j(B, x)` of Lemma 2, with `k = |x|`. -/
def g (B x : Finset ℕ) (j : ℕ) : ℕ :=
  if j ≤ x.card then (range j \ x).card + (B ∩ Ico j x.card).card
  else (x \ range j).card + (Ico x.card j \ B).card

lemma ht_input (x : Finset ℕ) (j : ℕ) : ht (input x) j = ((x ∩ range j).card : ℤ) := by
  rw [ht, inter_comm, ← filter_mem_eq_inter, card_filter]
  simp [input]

lemma range_union_Ico {j k : ℕ} (h : j ≤ k) : range j ∪ Ico j k = range k := by
  ext z; simp only [mem_union, mem_range, mem_Ico]; omega

lemma disj_range_Ico (j k : ℕ) : Disjoint (range j) (Ico j k) := by
  rw [disjoint_left]; intro z; simp only [mem_range, mem_Ico]; omega

/-- The identity behind Lemma 2 (a). -/
lemma term_eq (B x : Finset ℕ) (j : ℕ) :
    ((x ∩ range j).card : ℤ) - (range j \ B).card = (B ∩ range x.card).card - g B x j := by
  unfold g
  split_ifs with h
  · have h1 := card_inter_add_card_sdiff (range j) x
    have h2 := card_inter_add_card_sdiff (range j) B
    have h3 : (B ∩ range x.card).card = (B ∩ range j).card + (B ∩ Ico j x.card).card := by
      rw [← range_union_Ico h, inter_union_distrib_left, card_union_of_disjoint]
      exact (disj_range_Ico _ _).mono inter_subset_right inter_subset_right
    rw [inter_comm] at h1 h2
    rw [card_range] at h1 h2
    push_cast; omega
  · have h' : x.card ≤ j := by omega
    have h1 := card_inter_add_card_sdiff x (range j)
    have h2 := card_inter_add_card_sdiff (range x.card) B
    have h3 : (range j \ B).card = (range x.card \ B).card + (Ico x.card j \ B).card := by
      rw [← range_union_Ico h', union_sdiff_distrib, card_union_of_disjoint]
      exact (disj_range_Ico _ _).mono sdiff_subset sdiff_subset
    rw [inter_comm (range x.card) B, card_range] at h2
    push_cast; omega

/-- `δ` of the paper, for a general set `B`. -/
def delta (n : ℕ) (B x : Finset ℕ) : ℤ := (B ∩ range x.card).card - phi n B x

/-- **Lemma 2 (a)**, first half: `δ` is a lower bound of the numbers `g_j` ... -/
lemma delta_le (B x : Finset ℕ) {j : ℕ} (hj : j ≤ n) : delta n B x ≤ g B x j := by
  have h := le_mx (n := n) (f := fun j => ((x ∩ range j).card : ℤ) - (range j \ B).card) hj
  simp only [term_eq] at h
  simp only [delta, phi, term_eq]
  linarith

/-- ... and it is attained. So `φ_B(x) = |B ∩ [k]| - min_j g_j(B, x)`. -/
lemma exists_delta (n : ℕ) (B x : Finset ℕ) : ∃ j ≤ n, delta n B x = g B x j := by
  obtain ⟨j, hj, h⟩ :=
    exists_mx n fun j => ((x ∩ range j).card : ℤ) - (range j \ B).card
  refine ⟨j, hj, ?_⟩
  simp only [term_eq] at h
  simp only [delta, phi, term_eq]
  linarith

lemma delta_nonneg (n : ℕ) (B x : Finset ℕ) : 0 ≤ delta n B x := by
  obtain ⟨j, -, h⟩ := exists_delta n B x
  rw [h]; positivity

lemma phi_le (n : ℕ) (B x : Finset ℕ) : phi n B x ≤ (B ∩ range x.card).card := by
  have := delta_nonneg n B x
  unfold delta at this; linarith

/-- Conditions (a1) and (a2) of Lemma 2. -/
def Tight (B x : Finset ℕ) (j : ℕ) : Prop :=
  (j ≤ x.card ∧ range j ⊆ x ∧ ∀ z ∈ B, j ≤ z → x.card ≤ z) ∨
  (x.card ≤ j ∧ x ⊆ range j ∧ ∀ z, x.card ≤ z → z < j → z ∈ B)

lemma g_eq_zero_iff (B x : Finset ℕ) (j : ℕ) : g B x j = 0 ↔ Tight B x j := by
  have e1 : (range j \ x).card = 0 ↔ range j ⊆ x := by rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  have e2 : (x \ range j).card = 0 ↔ x ⊆ range j := by rw [card_eq_zero, sdiff_eq_empty_iff_subset]
  have e3 : (B ∩ Ico j x.card).card = 0 ↔ ∀ z ∈ B, j ≤ z → x.card ≤ z := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_inter, mem_Ico, not_and, not_lt]
  have e4 : (Ico x.card j \ B).card = 0 ↔ ∀ z, x.card ≤ z → z < j → z ∈ B := by
    rw [card_eq_zero, sdiff_eq_empty_iff_subset]
    constructor
    · intro h z h1 h2; exact h (mem_Ico.2 ⟨h1, h2⟩)
    · intro h z hz; exact h z (mem_Ico.1 hz).1 (mem_Ico.1 hz).2
  unfold g Tight
  split_ifs with h
  · rw [Nat.add_eq_zero_iff, e1, e3]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨-, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h1, h2⟩
      · have hj : j = x.card := le_antisymm h h0
        have : x = range j := eq_of_subset_of_card_le h1 (by rw [card_range]; exact h)
        exact ⟨this ▸ Subset.rfl, fun z _ hz => hj ▸ hz⟩
  · rw [Nat.add_eq_zero_iff, e2, e4]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, h1, h2⟩
    · rintro (⟨h0, -⟩ | ⟨-, h1, h2⟩)
      · exact absurd h0 h
      · exact ⟨h1, h2⟩

/-- **Lemma 2 (a)**, the case of equality. -/
lemma phi_eq_iff (n : ℕ) (B x : Finset ℕ) :
    phi n B x = (B ∩ range x.card).card ↔ ∃ j ≤ n, Tight B x j := by
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := exists_delta n B x
    refine ⟨j, hj, (g_eq_zero_iff B x j).1 ?_⟩
    unfold delta at e; rw [h, sub_self] at e; exact_mod_cast e.symm
  · rintro ⟨j, hj, h⟩
    have h1 := delta_le B x hj
    rw [(g_eq_zero_iff B x j).2 h] at h1
    have h2 := delta_nonneg n B x
    unfold delta at h1 h2; push_cast at h1; linarith

/-- **Lemma 2 (b)**. -/
lemma phi_range (B : Finset ℕ) {k : ℕ} (hk : k ≤ n) :
    phi n B (range k) = (B ∩ range k).card := by
  have := (phi_eq_iff n B (range k)).2 ⟨k, hk, Or.inl ⟨by simp, Subset.rfl, by simp⟩⟩
  simpa using this

/-- **Lemma 2 (c)**. -/
lemma phi_transfer {B C x : Finset ℕ} (h : phi n B x = (B ∩ range x.card).card)
    (h1 : ∀ z ∈ C, z < x.card → z ∈ B) (h2 : ∀ z ∈ B, x.card ≤ z → z ∈ C) :
    phi n C x = (C ∩ range x.card).card := by
  rw [phi_eq_iff] at h ⊢
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, hj, ?_⟩
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine Or.inl ⟨a, b, fun z hz hjz => ?_⟩
    by_contra hcon
    exact hcon (c z (h1 z hz (by omega)) hjz)
  · exact Or.inr ⟨a, b, fun z hz hzj => h2 z (c z hz hzj) hz⟩

/-! ### Corollary 1 -/

@[simp] lemma A_zero (m : ℕ) : A w m 0 = range m := by ext z; simp [mem_A]

/-- **Corollary 1**, the heights in the full network. -/
theorem ht_full (hw : IsReduced n N w) (x : Finset ℕ) {t m : ℕ} (ht' : t ≤ N) (hm : m ≤ n) :
    ht (state w ∅ x t) m = phi n (A w m t) x := by
  have h1 : state w ∅ x t = evo w (input x) 0 t := by
    have := state_add (w := w) (S := ∅) (x := x) (s := 0) (k := t) (by simp)
    rwa [zero_add] at this
  have h2 := height_formula hw (input x) 0 (k := t) (by omega) hm
  rw [h1, h2]
  simp only [zero_add, A_zero, ht_input, phi]

lemma IsReduced.A_final (hw : IsReduced n N w) {m : ℕ} (hm : m ≤ n) :
    A w m N = Ico (n - m) n := by
  ext z
  rw [mem_A, mem_Ico]
  constructor
  · intro h
    have hz : z < n := (hw.pos_lt le_rfl).1 (by omega)
    rw [hw.pos_final hz] at h; omega
  · rintro ⟨h1, h2⟩
    rw [hw.pos_final h2]; omega

lemma card_le_of_subset_range {x : Finset ℕ} (hx : x ⊆ range n) : x.card ≤ n := by
  simpa using card_le_card hx

/-- **Corollary 1**, the final heights. -/
theorem ht_full_final (hw : IsReduced n N w) {x : Finset ℕ} (hx : x ⊆ range n) {m : ℕ}
    (hm : m ≤ n) : ht (state w ∅ x N) m = max 0 ((m : ℤ) + x.card - n) := by
  rw [ht_full hw x le_rfl hm, hw.A_final hm]
  have hc : ∀ j ≤ n, (range j \ Ico (n - m) n).card = min j (n - m) := fun j hj => by
    have : range j \ Ico (n - m) n = range (min j (n - m)) := by
      ext z; simp only [mem_sdiff, mem_range, mem_Ico]; omega
    rw [this, card_range]
  have hk := card_le_of_subset_range hx
  apply mx_eq
  · intro j hj
    rw [hc j hj]
    have h1 : (x ∩ range j).card ≤ x.card := card_le_card inter_subset_left
    have h2 : (x ∩ range j).card ≤ j := by
      simpa using card_le_card (inter_subset_right (s₁ := x) (s₂ := range j))
    omega
  · rcases le_total ((m : ℤ) + x.card - n) 0 with h | h
    · exact ⟨0, by omega, by rw [max_eq_left h]; simp⟩
    · refine ⟨n, le_rfl, ?_⟩
      rw [max_eq_right h, hc n le_rfl, inter_eq_left.2 hx]; omega

/-- **Corollary 1**: the full network sorts every input. -/
theorem full_sorts (hw : IsReduced n N w) {x : Finset ℕ} (hx : x ⊆ range n) :
    Sorted n (state w ∅ x N) := by
  rw [sorted_iff]
  intro m hm
  have h := ht_full_final hw hx le_rfl
  rw [ht_full_final hw hx hm, h]
  have := card_le_of_subset_range hx
  omega

end OneThird
