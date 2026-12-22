import OneThird.Triple

/-!
# The bubble word and sharpness

The bubble word consists of the passes `0, 1, ..., n-2-i` for `i = 0, ..., n-2`.
-/

namespace OneThird

open Finset

variable {n : ℕ}

/-- The pass `i` and the comparator `j` of letter `t` of the bubble word. -/
def pass (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => if (pass n t).1 + (pass n t).2 + 2 < n then ((pass n t).1, (pass n t).2 + 1)
      else ((pass n t).1 + 1, 0)

/-- The bubble word. -/
def bubble (n t : ℕ) : ℕ := (pass n t).2

/-- The line on wire `p` just before comparator `j` of pass `i`. -/
def bubbleLine (n i j p : ℕ) : ℕ :=
  if p < j then i + p + 1 else if p = j then i else if p + i < n then i + p
  else if p < n then n - 1 - p else p

lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m + m.choose 2 := by
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]

/-- Where the bubble word is at time `t`, and the lines at this time. -/
lemma bubble_inv (hn : 2 ≤ n) {t : ℕ} (ht' : t ≤ n.choose 2) :
    ∃ i j, pass n t = (i, j) ∧ (i + j + 1 < n ∨ i + 1 = n ∧ j = 0) ∧
      t + (n - i).choose 2 = n.choose 2 + j ∧
      ∀ p, line (bubble n) t p = bubbleLine n i j p := by
  induction t with
  | zero =>
    refine ⟨0, 0, rfl, by omega, by simp, fun p => ?_⟩
    simp only [line, Equiv.Perm.one_apply, bubbleLine]
    split_ifs <;> omega
  | succ t ih =>
    obtain ⟨i, j, h1, h2, h3, h4⟩ := ih (by omega)
    have h5 : i + j + 1 < n := by
      rcases h2 with h | ⟨h, rfl⟩
      · exact h
      · rw [show n - i = 1 by omega] at h3; simp at h3; omega
    have hb : bubble n t = j := by rw [bubble, h1]
    have hl : ∀ p, line (bubble n) (t + 1) p
        = bubbleLine n i j (if p = j then j + 1 else if p = j + 1 then j else p) := fun p => by
      rw [line, Equiv.Perm.mul_apply, h4, hb, Equiv.swap_apply_def]
    by_cases h : i + j + 2 < n
    · refine ⟨i, j + 1, by simp only [pass, h1]; exact ite_eq_left h, by omega, by omega,
        fun p => ?_⟩
      rw [hl]; simp only [bubbleLine]; split_ifs <;> omega
    · refine ⟨i + 1, 0, by simp only [pass, h1]; exact ite_eq_right h, by omega, ?_, fun p => ?_⟩
      · have := choose_two_succ (n - (i + 1))
        rw [show n - (i + 1) + 1 = n - i by omega] at this
        omega
      · rw [hl]; simp only [bubbleLine]; split_ifs <;> omega

/-- The same for a letter, that is for `t < n.choose 2`. -/
lemma bubble_letter (hn : 2 ≤ n) {t : ℕ} (ht' : t < n.choose 2) :
    ∃ i, i + bubble n t + 1 < n ∧ ∀ p, line (bubble n) t p = bubbleLine n i (bubble n t) p := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := bubble_inv hn ht'.le
  have hb : bubble n t = j := by rw [bubble, h1]
  refine ⟨i, ?_, hb ▸ h4⟩
  rw [hb]
  rcases h2 with h | ⟨h, rfl⟩
  · exact h
  · rw [show n - i = 1 by omega] at h3; simp at h3; omega

/-- **Theorem 7 (a)** of the paper: the bubble word is a reduced word. -/
theorem bubble_isReduced (hn : 2 ≤ n) : IsReduced n (n.choose 2) (bubble n) where
  lt t ht' := by obtain ⟨i, h1, -⟩ := bubble_letter hn ht'; omega
  up t ht' := by
    obtain ⟨i, h1, h2⟩ := bubble_letter hn ht'
    rw [h2, h2]; simp only [bubbleLine]; split_ifs <;> omega
  final p hp := by
    obtain ⟨i, j, h1, h2, h3, h4⟩ := bubble_inv hn le_rfl
    have : i + 1 = n ∧ j = 0 := by
      rcases h2 with h | h
      · have := choose_two_succ (n - i - 1)
        rw [show n - i - 1 + 1 = n - i by omega] at this
        omega
      · exact h
    rw [h4]; simp only [bubbleLine]; split_ifs <;> omega

/-- **Theorem 7 (a)**: the sets `L_e = [a, b)` and `R_e = [a + 1, b + 1)` for the letter `ab`. -/
lemma bubble_LR (hn : 2 ≤ n) {e a b : ℕ} (h : IsLetter (n.choose 2) (bubble n) e a b) :
    L (bubble n) e = Ico a b ∧ R (bubble n) e = Ico (a + 1) (b + 1) := by
  obtain ⟨i, h1, h2⟩ := bubble_letter hn h.lt
  have ha : i = a := by rw [← h.lo, lo, h2]; simp [bubbleLine]
  have hb : i + bubble n e + 1 = b := by
    rw [← h.hi, hi, h2]; simp only [bubbleLine]; split_ifs <;> omega
  have hA : ∀ z, z ∈ A (bubble n) (bubble n e) e ↔ a + 1 ≤ z ∧ z < b := fun z => by
    have h3 := line_pos (w := bubble n) e z
    rw [h2] at h3
    rw [mem_A]
    generalize pos (bubble n) e z = p at *
    simp only [bubbleLine] at h3
    split_ifs at h3 <;> omega
  constructor
  · ext z; rw [L_eq, mem_insert, hA, h.lo, mem_Ico]; omega
  · ext z; rw [R_eq, mem_insert, hA, h.hi, mem_Ico]; omega

/-- Half of **Theorem 7 (b)**: an input that fails without the letter `ab` lies in `[b]`. -/
lemma bubble_F_subset (hn : 2 ≤ n) {e a b : ℕ} (h : IsLetter (n.choose 2) (bubble n) e a b)
    {x : Finset ℕ} (hx : x ∈ F n (n.choose 2) (bubble n) {e}) :
    x ⊆ range b ∧ a < x.card := by
  rw [mem_F_one' (bubble_isReduced hn) h.lt, h.lo, h.hi, (bubble_LR hn h).1] at hx
  obtain ⟨-, ⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨j, -, h4⟩ := (phi_eq_iff _ _ _).1 h3
  refine ⟨?_, h1⟩
  rcases h4 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
  · have hj : j = x.card := by
      by_contra hne
      have := p3 (x.card - 1) (mem_Ico.2 ⟨by omega, by omega⟩) (by omega)
      omega
    have : range j = x := eq_of_subset_of_card_le p2 (by rw [card_range, hj])
    rw [← this]; exact range_subset_range.2 (by omega)
  · have hj : j ≤ b := by
      by_contra hne
      have := mem_Ico.1 (p3 b h2 (by omega))
      omega
    exact p2.trans (range_subset_range.2 hj)

/-- **Theorem 7 (b)**, the failing set: `F_{ab} = {x ⊆ [b] : |x| > a}`. -/
theorem bubble_F_eq (hn : 2 ≤ n) {e a b : ℕ} (h : IsLetter (n.choose 2) (bubble n) e a b) :
    F n (n.choose 2) (bubble n) {e} = (range b).powerset.filter fun x => a < x.card := by
  have hw := bubble_isReduced hn
  have hb : b < n := by have := hw.hi_lt h.lt; rwa [h.hi] at this
  ext x
  rw [mem_filter, mem_powerset]
  refine ⟨fun hx => bubble_F_subset hn h hx, fun ⟨h1, h2⟩ => ?_⟩
  have h3 := card_le_of_subset_range h1
  rw [mem_F_one' hw h.lt, h.lo, h.hi, (bubble_LR hn h).1]
  refine ⟨h1.trans (range_subset_range.2 hb.le), ⟨h2, h3⟩, (phi_eq_iff _ _ _).2 ⟨b, hb.le, ?_⟩⟩
  exact Or.inr ⟨h3, h1, fun z hz hzb => mem_Ico.2 ⟨by omega, hzb⟩⟩

/-- **C1**, Theorem 7 (b) of the paper: `D({ab}) = ∑_{r = a + 1}^{b} C(b, r)`. -/
theorem bubble_D (hn : 2 ≤ n) {e a b : ℕ} (h : IsLetter (n.choose 2) (bubble n) e a b) :
    D n (n.choose 2) (bubble n) {e} = ∑ r ∈ Icc (a + 1) b, b.choose r := by
  rw [D, bubble_F_eq hn h, card_eq_sum_card_fiberwise (f := card) (t := Icc (a + 1) b)]
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    have : ((range b).powerset.filter fun x => a < x.card).filter (fun x => x.card = r)
        = powersetCard r (range b) := by
      ext x; simp only [mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [this, card_powersetCard, card_range]
  · intro x hx
    rw [mem_coe, mem_filter, mem_powerset] at hx
    have := card_le_of_subset_range hx.1
    rw [mem_coe, mem_Icc]; omega

/-- Comparator `j` of pass `i` exchanges the lines `i` and `i + j + 1`. -/
theorem bubble_isLetter (hn : 2 ≤ n) {t i j : ℕ} (ht' : t < n.choose 2) (h : pass n t = (i, j)) :
    IsLetter (n.choose 2) (bubble n) t i (i + j + 1) := by
  obtain ⟨i', j', h1, h2, h3, h4⟩ := bubble_inv hn ht'.le
  obtain ⟨rfl, rfl⟩ : i = i' ∧ j = j' := by rw [h] at h1; simpa using h1
  have hb : bubble n t = j := by rw [bubble, h]
  have h5 : i + j + 1 < n := by
    rcases h2 with h | ⟨h, rfl⟩
    · exact h
    · rw [show n - i = 1 by omega] at h3; simp at h3; omega
  refine ⟨ht', ?_, ?_⟩
  · rw [lo, h4, hb]; simp [bubbleLine]
  · rw [hi, h4, hb]
    simp only [bubbleLine]; split_ifs <;> omega

/-- C1 by pass and comparator. -/
theorem bubble_D_pass (hn : 2 ≤ n) {t i j : ℕ} (ht' : t < n.choose 2) (h : pass n t = (i, j)) :
    D n (n.choose 2) (bubble n) {t} = ∑ r ∈ Icc (i + 1) (i + j + 1), (i + j + 1).choose r :=
  bubble_D hn (bubble_isLetter hn ht' h)

/-- `ε(ac, bd) ≥ 1` in the bubble word. -/
theorem bubble_eps_pos (hn : 2 ≤ n) {a b c d ac bd : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : IsLetter (n.choose 2) (bubble n) ac a c) (h2 : IsLetter (n.choose 2) (bubble n) bd b d) :
    ac < bd ∧ 1 ≤ eps n (n.choose 2) (bubble n) ac bd := by
  have hw := bubble_isReduced hn
  have hd : d < n := by have := hw.hi_lt h2.lt; rwa [h2.hi] at this
  obtain ⟨Le, Re⟩ := bubble_LR hn h1
  obtain ⟨Lf, Rf⟩ := bubble_LR hn h2
  have hlt : ac < bd := by
    rw [← h1.cross hw h2.lt.le]
    have k1 : c ∈ L (bubble n) bd := by rw [Lf, mem_Ico]; omega
    have k2 : a ∉ L (bubble n) bd := by rw [Lf, mem_Ico]; omega
    rw [L, mem_A] at k1 k2
    omega
  refine ⟨hlt, ?_⟩
  -- the inputs `x' ∪ {n - 1}` with `x' ⊆ [c]` and `|x'| ≥ b`
  let X := (range c).powerset.filter fun x => b ≤ x.card
  have hn1 : ∀ x ∈ X, n - 1 ∉ x := fun x hx h => by
    have := mem_range.1 (mem_powerset.1 (mem_filter.1 hx).1 h); omega
  have hH : X.image (insert (n - 1)) ⊆ G n (bubble n) ac bd \
      (F n (n.choose 2) (bubble n) {ac} ∪ F n (n.choose 2) (bubble n) {bd}) := by
    intro y hy
    obtain ⟨x, hxX, rfl⟩ := mem_image.1 hy
    have hx := mem_powerset.1 (mem_filter.1 hxX).1
    have hbx : b ≤ x.card := (mem_filter.1 hxX).2
    have hcx : x.card ≤ c := card_le_of_subset_range hx
    have hcard : (insert (n - 1) x).card = x.card + 1 := card_insert_of_notMem (hn1 x hxX)
    rw [mem_sdiff, mem_union, G, mem_filter, mem_powerset, hcard]
    refine ⟨⟨fun z hz => ?_, ?_⟩, ?_⟩
    · rw [mem_insert] at hz; rw [mem_range]
      rcases hz with h | h
      · omega
      · have := mem_range.1 (hx h); omega
    · have t := le_mx (n := n) (f := fun j => ((insert (n - 1) x ∩ range j).card : ℤ)
        - (range j \ Ico a c).card) (show c ≤ n by omega)
      have e1 : insert (n - 1) x ∩ range c = x := by
        rw [insert_inter_of_notMem (by rw [mem_range]; omega), inter_eq_left.2 hx]
      have e2 : range c \ Ico a c = range a := by
        ext z; simp only [mem_sdiff, mem_range, mem_Ico]; omega
      have e3 : Ico (a + 1) (c + 1) \ Ico b d = Ico (a + 1) b := by
        ext z; simp only [mem_sdiff, mem_Ico]; omega
      have e4 : Ico (b + 1) (d + 1) ∩ range (x.card + 1) = Ico (b + 1) (x.card + 1) := by
        ext z; simp only [mem_inter, mem_range, mem_Ico]; omega
      simp only [e1, e2, card_range] at t
      rw [Le, Re, Lf, Rf, e3, e4, Nat.card_Ico, Nat.card_Ico, phi]
      omega
    · rintro (h | h)
      · have := mem_range.1 ((bubble_F_subset hn h1 h).1 (mem_insert_self _ _)); omega
      · have := mem_range.1 ((bubble_F_subset hn h2 h).1 (mem_insert_self _ _)); omega
  have hI : F n (n.choose 2) (bubble n) {ac} ∩ F n (n.choose 2) (bubble n) {bd}
      ⊆ X.erase (range b) := by
    intro x hx
    rw [mem_inter] at hx
    have k1 := bubble_F_subset hn h1 hx.1
    have k2 := bubble_F_subset hn h2 hx.2
    refine mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_powerset.2 k1.1, k2.2.le⟩⟩
    rintro rfl
    rw [card_range] at k2; omega
  have hb : range b ∈ X :=
    mem_filter.2 ⟨mem_powerset.2 (range_subset_range.2 hbc.le), by rw [card_range]⟩
  have c1 := card_le_card hH
  rw [card_image_of_injOn] at c1
  · have c2 := card_le_card hI
    have c3 := card_erase_add_one hb
    rw [eps_eq hw hlt h2.lt]
    omega
  · intro x hx y hy hxy
    have := congrArg (fun s => s.erase (n - 1)) hxy
    simpa only [erase_insert (hn1 x hx), erase_insert (hn1 y hy)] using this

/-- **Theorem 2** of the paper (sharpness), for the bubble word. -/
theorem bubble_syn (hn : 2 ≤ n) : syn n (n.choose 2) (bubble n) = (n + 1).choose 4 := by
  have hw := bubble_isReduced hn
  refine syn_eq_of hw fun a b c d hab hbc hcd hd => ?_
  obtain ⟨ac, h1⟩ := exists_isLetter hw (hab.trans hbc) (by omega : c < n)
  obtain ⟨bd, h2⟩ := exists_isLetter hw (hbc.trans hcd) hd
  obtain ⟨h3, h4⟩ := bubble_eps_pos hn hab hbc hcd h1 h2
  refine ⟨ac, bd, h3, h2.lt, by omega, ?_⟩
  ext z; simp only [lines, h1.lo, h1.hi, h2.lo, h2.hi, mem_insert, mem_singleton]; omega

/-- **Theorem 2** of the paper: for every `n ≥ 3` some reduced word has exactly one third of its
pairs of letters synergistic, and this number is positive. -/
theorem sharpness (hn : 3 ≤ n) : ∃ N w, IsReduced n N w ∧ syn n N w = (n + 1).choose 4 ∧
    3 * syn n N w = (pairs N).card ∧ 0 < syn n N w := by
  have h := bubble_syn (n := n) (by omega)
  refine ⟨_, _, bubble_isReduced (by omega), h, ?_, ?_⟩
  · rw [h, card_pairs, choose_identity]
  · rw [h]; exact Nat.choose_pos (by omega)

end OneThird
