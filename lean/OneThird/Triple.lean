import OneThird.Main

/-!
# The third bound of Theorem 5: `ε(ab, bc) ≥ 1`
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-- If some input satisfies the level criterion and no input fails for both letters, then
`ε(e, f) ≥ 1`. -/
lemma eps_pos_of_mem (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N) {x : Finset ℕ}
    (hx : x ∈ G n w e f \ (F n N w {e} ∪ F n N w {f}))
    (h0 : F n N w {e} ∩ F n N w {f} = ∅) : 1 ≤ eps n N w e f := by
  have := card_pos.2 ⟨x, hx⟩
  rw [eps_eq hw hef hf, h0, card_empty]; omega

/-- Lines that are above line `b` at time `s` and larger than `b` stay above it; lines that are
above `b` at time `t ≥ s` and smaller than `b` were above it at time `s`. This gives `ob = 0`. -/
lemma ob_eq_zero (hw : IsReduced n N w) {e f b k : ℕ} (hef : e < f) (hf : f < N) (hb : b ≤ k)
    (hk : k ≤ b + 1)
    (hR : ∀ z ≠ b, z ∈ R w e ↔ pos w (e + 1) z < pos w (e + 1) b)
    (hL : ∀ z ≠ b, z ∈ L w f ↔ pos w f z < pos w f b)
    (hbRL : b ∈ R w e ↔ b ∈ L w f) : ob n w e f k = 0 := by
  rw [ob, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, sdiff_eq_empty_iff_subset,
    sdiff_eq_empty_iff_subset]
  constructor
  · intro z hz
    rw [mem_inter, mem_range] at hz
    by_cases h : z = b
    · subst h; exact hbRL.2 hz.1
    · rw [hR z h]
      have h1 := (hL z h).1 hz.1
      by_contra h2
      have hne : pos w (e + 1) z ≠ pos w (e + 1) b := by rwa [Ne, pos_inj]
      have := hw.inv_mono (a := z) (b := b) (by omega) (Nat.succ_le_of_lt hef) hf.le
        (by simp only [Nat.succ_eq_add_one]; omega)
      omega
  · intro z hz
    rw [mem_inter, mem_Ico] at hz
    by_cases h : z = b
    · subst h; exact hbRL.1 hz.1
    · rw [hL z h]
      exact hw.inv_mono (a := b) (b := z) (by omega) (Nat.succ_le_of_lt hef) hf.le
        ((hR z h).1 hz.1)

/-- `ε(ab, bc) ≥ 1` for lines `a < b < c`. -/
theorem three_lines_middle (hw : IsReduced n N w) {a b c ab bc : ℕ} (hab : a < b) (hbc : b < c)
    (h1 : IsLetter N w ab a b) (h2 : IsLetter N w bc b c) : 1 ≤ eps n N w ab bc := by
  have hc : c < n := by have := hw.hi_lt h2.lt; rwa [h2.hi] at this
  have hne : ab ≠ bc := by rintro rfl; have := h1.lo; have := h2.lo; omega
  have hdisj : F n N w {ab} ∩ F n N w {bc} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, mem_F_one' hw h1.lt, mem_F_one' hw h2.lt, h1.hi, h2.lo] at hx
    omega
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- the letter `ab` comes first
    have hcard : (insert (n - 1) (range b)).card = b + 1 := by
      rw [card_insert_of_notMem (by rw [mem_range]; omega), card_range]
    have hx : insert (n - 1) (range b) ⊆ range n := by
      intro z hz; rw [mem_insert, mem_range] at hz; rw [mem_range]; omega
    have q1 : pos w (ab + 1) b = w ab := by rw [← h1.hi]; exact pos_succ_hi ab
    have q2 : pos w bc b = w bc := by rw [← h2.lo]; exact pos_lo bc
    refine eps_pos_of_mem hw hlt h2.lt (x := insert (n - 1) (range b)) ?_ hdisj
    rw [level_c hw hx hlt h2.lt, hcard]
    have hchi : chi w ab (b + 1) = 0 := by
      rw [chi, h1.lo, h1.hi]; exact ite_eq_right (by omega)
    refine ⟨by rw [chi, h2.lo, h2.hi]; exact ite_eq_left (by omega), ?_, ?_, ?_⟩
    · refine ob_eq_zero hw (b := b) hlt h2.lt (by omega) le_rfl (fun z hz => ?_)
        (fun z hz => ?_) ?_
      · have : pos w (ab + 1) z ≠ pos w (ab + 1) b := by rwa [Ne, pos_inj]
        rw [R, mem_A]; omega
      · have : pos w bc z ≠ pos w bc b := by rwa [Ne, pos_inj]
        rw [L, mem_A]; omega
      · rw [R, L, mem_A, mem_A]; omega
    · rw [hchi]
      have ht : Tight (L w ab) (insert (n - 1) (range b)) b := by
        refine Or.inl ⟨by omega, subset_insert _ _, fun z hz hbz => ?_⟩
        rw [hcard]
        have : z ≠ b := by rintro rfl; rw [← h1.hi] at hz; exact hi_notMem_L _ hz
        omega
      have h3 := delta_le (n := n) (L w ab) (insert (n - 1) (range b)) (j := b) (by omega)
      rw [(g_eq_zero_iff _ _ _).2 ht] at h3
      exact le_antisymm (by exact_mod_cast h3) (delta_nonneg _ _ _)
    · rw [mem_F_one' hw h2.lt]
      rintro ⟨-, -, h3⟩
      obtain ⟨j, -, h4⟩ := (phi_eq_iff _ _ _).1 h3
      rw [Tight, hcard] at h4
      rcases h4 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
      · have hbL : b ∈ L w bc := by rw [← h2.lo]; exact lo_mem_L _
        have := p3 b hbL
        have := p2 (mem_range.2 (show b < j by omega))
        rw [mem_insert, mem_range] at this; omega
      · have := mem_range.1 (p2 (mem_insert_self _ _))
        have := p3 c (by omega) (by omega)
        rw [← h2.hi] at this; exact hi_notMem_L _ this
  · -- the letter `bc` comes first
    have hcard : (Ico 1 (b + 1)).card = b := by rw [Nat.card_Ico]; omega
    have hx : Ico 1 (b + 1) ⊆ range n := by
      intro z hz; rw [mem_Ico] at hz; rw [mem_range]; omega
    have q1 : pos w (bc + 1) b = w bc + 1 := by rw [← h2.lo]; exact pos_succ_lo bc
    have q2 : pos w ab b = w ab + 1 := by rw [← h1.hi]; exact pos_hi ab
    rw [eps_comm]
    refine eps_pos_of_mem hw hlt h1.lt (x := Ico 1 (b + 1)) ?_ (by rw [inter_comm]; exact hdisj)
    rw [level_c hw hx hlt h1.lt, hcard]
    have hchi : chi w bc b = 0 := by
      rw [chi, h2.lo, h2.hi]; exact ite_eq_right (by omega)
    refine ⟨by rw [chi, h1.lo, h1.hi]; exact ite_eq_left (by omega), ?_, ?_, ?_⟩
    · refine ob_eq_zero hw (b := b) hlt h1.lt le_rfl (by omega) (fun z hz => ?_)
        (fun z hz => ?_) ?_
      · have : pos w (bc + 1) z ≠ pos w (bc + 1) b := by rwa [Ne, pos_inj]
        rw [R, mem_A]; omega
      · have : pos w ab z ≠ pos w ab b := by rwa [Ne, pos_inj]
        rw [L, mem_A]; omega
      · rw [R, L, mem_A, mem_A]; omega
    · rw [hchi]
      have ht : Tight (L w bc) (Ico 1 (b + 1)) (b + 1) := by
        refine Or.inr ⟨by omega, fun z hz => ?_, fun z hz hbz => ?_⟩
        · rw [mem_Ico] at hz; rw [mem_range]; omega
        · rw [hcard] at hz
          have : z = lo w bc := by rw [h2.lo]; omega
          rw [this]; exact lo_mem_L _
      have h3 := delta_le (n := n) (L w bc) (Ico 1 (b + 1)) (j := b + 1) (by omega)
      rw [(g_eq_zero_iff _ _ _).2 ht] at h3
      exact le_antisymm (by exact_mod_cast h3) (delta_nonneg _ _ _)
    · rw [mem_F_one' hw h1.lt]
      rintro ⟨-, -, h3⟩
      obtain ⟨j, -, h4⟩ := (phi_eq_iff _ _ _).1 h3
      rw [Tight, hcard] at h4
      rcases h4 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
      · have haL : a ∈ L w ab := by rw [← h1.lo]; exact lo_mem_L _
        have := p3 a haL
        have := p2 (mem_range.2 (show 0 < j by omega))
        rw [mem_Ico] at this; omega
      · have := mem_range.1 (p2 (mem_Ico.2 (⟨by omega, by omega⟩ : 1 ≤ b ∧ b < b + 1)))
        have := p3 b le_rfl this
        rw [← h1.hi] at this; exact hi_notMem_L _ this

/-- Split off the smallest element. -/
lemma peel {s : Finset ℕ} {m : ℕ} (h : s.card = m + 1) :
    ∃ a t, s = insert a t ∧ t.card = m ∧ ∀ z ∈ t, a < z := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  have ha := s.min'_mem hne
  refine ⟨s.min' hne, s.erase (s.min' hne), (insert_erase ha).symm, ?_, fun z hz => ?_⟩
  · have := card_erase_add_one ha; omega
  · have := s.min'_le z (mem_of_mem_erase hz)
    have := ne_of_mem_erase hz
    omega

lemma sorted3 {s : Finset ℕ} (h : s.card = 3) : ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  obtain ⟨a, t, rfl, h1, ha⟩ := peel h
  obtain ⟨b, u, rfl, h2, hb⟩ := peel h1
  obtain ⟨c, rfl⟩ := card_eq_one.1 h2
  exact ⟨a, b, c, ha b (by simp), hb c (by simp), rfl⟩

lemma sorted4 {s : Finset ℕ} (h : s.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} := by
  obtain ⟨a, t, rfl, h1, ha⟩ := peel h
  obtain ⟨b, c, d, h2, h3, rfl⟩ := sorted3 h1
  exact ⟨a, b, c, d, ha b (by simp), h2, h3, rfl⟩

/-- If every 4-set of lines contains a synergistic pair, then the bound on `syn` is attained. -/
theorem syn_eq_of (hw : IsReduced n N w)
    (h4 : ∀ a b c d, a < b → b < c → c < d → d < n →
      ∃ e f, e < f ∧ f < N ∧ 0 < eps n N w e f ∧ lines w e f = {a, b, c, d}) :
    syn n N w = (n + 1).choose 4 := by
  refine le_antisymm (syn_le hw) ?_
  have hsub : powersetCard 3 (range n) ∪ powersetCard 4 (range n) ⊆
      ((pairs N).filter fun u => 0 < eps n N w u.1 u.2).image fun u => lines w u.1 u.2 := by
    have key : ∀ e f, e < f → f < N → 0 < eps n N w e f → lines w e f ∈
        ((pairs N).filter fun u => 0 < eps n N w u.1 u.2).image fun u => lines w u.1 u.2 := by
      intro e f hef hf hp
      refine mem_image.2 ⟨(e, f), ?_, rfl⟩
      simp only [pairs, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨hef.trans hf, hf⟩, hef⟩, hp⟩
    intro s hs
    rw [mem_union, mem_powersetCard, mem_powersetCard] at hs
    rcases hs with ⟨hs, hc⟩ | ⟨hs, hc⟩
    · obtain ⟨a, b, c, hab, hbc, rfl⟩ := sorted3 hc
      have hcn : c < n := mem_range.1 (hs (by simp))
      obtain ⟨ab, h1⟩ := exists_isLetter hw hab (by omega)
      obtain ⟨bc, h2⟩ := exists_isLetter hw hbc hcn
      have hp := three_lines_middle hw hab hbc h1 h2
      have hne : ab ≠ bc := by rintro rfl; have := h1.lo; have := h2.lo; omega
      rcases lt_or_gt_of_ne hne with h | h
      · have := key ab bc h h2.lt (by omega)
        rwa [show lines w ab bc = {a, b, c} by
          ext z; simp only [lines, h1.lo, h1.hi, h2.lo, h2.hi, mem_insert, mem_singleton]
          omega] at this
      · have := key bc ab h h1.lt (by rw [eps_comm]; omega)
        rwa [show lines w bc ab = {a, b, c} by
          ext z; simp only [lines, h1.lo, h1.hi, h2.lo, h2.hi, mem_insert, mem_singleton]
          omega] at this
    · obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := sorted4 hc
      obtain ⟨e, f, h1, h2, h3, h5⟩ := h4 a b c d hab hbc hcd (mem_range.1 (hs (by simp)))
      rw [← h5]; exact key e f h1 h2 h3
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_union_of_disjoint, card_powersetCard, card_powersetCard, card_range] at h1
  · rwa [Nat.choose_succ_succ' n 3]
  · rw [disjoint_left]
    intro s h2 h3
    rw [mem_powersetCard] at h2 h3
    omega

end OneThird
