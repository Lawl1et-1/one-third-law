import OneThird.Phi

/-!
# The failing sets: Lemmas 3, 4 and 5
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-! ### Which inputs fail -/

lemma state_congr {S T x : Finset ℕ} {t : ℕ} (h : ∀ r < t, (r ∈ S ↔ r ∈ T)) :
    state w S x t = state w T x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, state, ih fun r hr => h r (by omega)]
    simp only [h t (by omega)]

lemma ht_state_n (hw : IsReduced n N w) {S x : Finset ℕ} (hx : x ⊆ range n) {t : ℕ}
    (h : t ≤ N) : ht (state w S x t) n = x.card := by
  induction t with
  | zero => rw [state, ht_input, inter_eq_left.2 hx]
  | succ t ih =>
    have := hw.lt t (by omega)
    rw [state]
    split_ifs
    · exact ih (by omega)
    · rw [ht_comp_ne _ _ (by omega), ih (by omega)]

lemma mem_F (hw : IsReduced n N w) {S x : Finset ℕ} :
    x ∈ F n N w S ↔ x ⊆ range n ∧
      ∃ m ≤ n, ht (state w S x N) m ≠ max 0 ((m : ℤ) + x.card - n) := by
  rw [F, mem_filter, mem_powerset]
  refine and_congr_right fun hx => ?_
  rw [sorted_iff, ht_state_n hw hx le_rfl]
  push Not
  rfl

/-- The minimum principle in the proof of Lemma 3. -/
lemma min_principle (hw : IsReduced n N w) {Q : Finset ℕ} (hQ : Q ⊆ range n) {k : ℕ}
    (hk : k ≤ n) (h : ℤ) :
    (∃ m ≤ n, max 0 ((m : ℤ) + k - n) < h - (Q \ A w m N).card) ↔
      ((Q ∩ range k).card : ℤ) < h := by
  constructor
  · rintro ⟨m, hm, hlt⟩
    rw [hw.A_final hm] at hlt
    have h1 : Q ∩ range k ⊆ (Q \ Ico (n - m) n) ∪ Ico (n - m) k := by
      intro z
      simp only [mem_inter, mem_union, mem_sdiff, mem_range, mem_Ico]
      intro ⟨a, b⟩
      by_cases h : n - m ≤ z
      · exact Or.inr ⟨h, b⟩
      · exact Or.inl ⟨a, fun h' => h h'.1⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [Nat.card_Ico] at h2
    omega
  · intro hlt
    refine ⟨n - k, by omega, ?_⟩
    rw [hw.A_final (by omega)]
    have h1 : Q \ Ico (n - (n - k)) n ⊆ Q ∩ range k := by
      intro z
      simp only [mem_inter, mem_sdiff, mem_range, mem_Ico]
      intro ⟨a, b⟩
      have := mem_range.1 (hQ a)
      exact ⟨a, by omega⟩
    have h2 := card_le_card h1
    omega

lemma A_subset (hw : IsReduced n N w) {m t : ℕ} (hm : m ≤ n) (ht' : t ≤ N) :
    A w m t ⊆ range n := by
  intro z hz
  rw [mem_A] at hz
  exact mem_range.2 ((hw.pos_lt ht').1 (by omega))

lemma L_subset (hw : IsReduced n N w) {e : ℕ} (he : e < N) : L w e ⊆ range n :=
  A_subset hw (by have := hw.lt e he; omega) he.le

lemma R_subset (hw : IsReduced n N w) {e : ℕ} (he : e < N) : R w e ⊆ range n :=
  A_subset hw (by have := hw.lt e he; omega) he

/-! ### Lemma 3 -/

/-- The heights after one deletion. -/
lemma one_deletion (hw : IsReduced n N w) (x : Finset ℕ) {e t m : ℕ} (het : e < t)
    (ht' : t ≤ N) (hm : m ≤ n) :
    ht (state w {e} x t) m
      = max (ht (state w ∅ x t) m) (phi n (L w e) x - (R w e \ A w m t).card) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = e + 1 + k := ⟨t - (e + 1), by omega⟩
  have hlt := hw.lt e (by omega)
  have h1 : state w {e} x (e + 1) = state w ∅ x e := by
    rw [state, ite_eq_left (mem_singleton_self e)]
    exact state_congr fun r hr => by simp; omega
  have h2 : state w ∅ x (e + 1) = comp (w e) (state w ∅ x e) := by
    rw [state, ite_eq_right (notMem_empty e)]
  rw [state_add (S := {e}) (s := e + 1) fun t h _ => by simp; omega,
    state_add (S := ∅) (s := e + 1) fun t _ _ => notMem_empty t, h1]
  have h3 : ht (state w ∅ x e) (w e + 1) = phi n (L w e) x := ht_full hw x (by omega) (by omega)
  rw [← h3]
  refine propagate hw ht' (by omega) (fun j _ hj => ?_) ?_ hm
  · rw [h2, ht_comp_ne _ _ hj]
  · rw [h2]; exact ht_comp_le _ _ _

/-- The heights at the end after two deletions. -/
lemma two_deletions (hw : IsReduced n N w) (x : Finset ℕ) {e f m : ℕ} (hef : e < f)
    (hf : f < N) (hm : m ≤ n) :
    ht (state w {e, f} x N) m
      = max (ht (state w {e} x N) m)
        (max (phi n (L w f) x) (phi n (L w e) x - (R w e \ L w f).card)
          - (R w f \ A w m N).card) := by
  obtain ⟨k, hk⟩ : ∃ k, N = f + 1 + k := ⟨N - (f + 1), by omega⟩
  have hlt := hw.lt f hf
  have h1 : state w {e, f} x (f + 1) = state w {e} x f := by
    rw [state, ite_eq_left (by simp)]
    exact state_congr fun r hr => by simp; omega
  have h2 : state w {e} x (f + 1) = comp (w f) (state w {e} x f) := by
    rw [state, ite_eq_right (by simp; omega)]
  have h3 : ht (state w {e} x f) (w f + 1)
      = max (phi n (L w f) x) (phi n (L w e) x - (R w e \ L w f).card) := by
    rw [one_deletion hw x hef hf.le (by omega), ht_full hw x hf.le (by omega)]; rfl
  rw [← h3]
  have e1 : state w {e, f} x N = evo w (state w {e} x f) (f + 1) k := by
    rw [hk, state_add (S := {e, f}) (s := f + 1) fun t h _ => by simp; omega, h1]
  have e2 : state w {e} x N = evo w (state w {e} x (f + 1)) (f + 1) k := by
    rw [hk, state_add (S := {e}) (s := f + 1) fun t h _ => by simp; omega]
  have key := propagate hw (y := state w {e} x (f + 1)) (z := state w {e} x f) (s := f + 1)
    (k := k) (r := w f + 1) (by omega) (by omega)
    (fun j _ hj => by rw [h2, ht_comp_ne _ _ hj]) (by rw [h2]; exact ht_comp_le _ _ _) hm
  rw [e1, e2, key, ← hk]; rfl

/-- **Lemma 3 (a)**, first description. -/
lemma mem_F_one (hw : IsReduced n N w) {x : Finset ℕ} {e : ℕ} (he : e < N) :
    x ∈ F n N w {e} ↔
      x ⊆ range n ∧ ((R w e ∩ range x.card).card : ℤ) < phi n (L w e) x := by
  rw [mem_F hw]
  refine and_congr_right fun hx => ?_
  rw [← min_principle hw (R_subset hw he) (card_le_of_subset_range hx)]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  rw [one_deletion hw x he le_rfl hm, ht_full_final hw hx hm]
  constructor
  · intro h; by_contra h'; exact h (max_eq_left (not_lt.1 h'))
  · intro h; rw [max_eq_right h.le]; exact h.ne'

/-- `G_{ef}` of Lemma 3. -/
def G (n : ℕ) (w : ℕ → ℕ) (e f : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun x =>
    ((R w e \ L w f).card : ℤ) + (R w f ∩ range x.card).card < phi n (L w e) x

/-- **Lemma 3 (b)**. -/
lemma F_two (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N) :
    F n N w {e, f} = F n N w {e} ∪ F n N w {f} ∪ G n w e f := by
  ext x
  rw [mem_union, mem_union]
  by_cases hx : x ⊆ range n
  swap
  · have h : ∀ S, x ∉ F n N w S := fun S h => hx ((mem_F hw).1 h).1
    simp only [h, G, mem_filter, mem_powerset, hx, false_and, or_false]
  have hk := card_le_of_subset_range hx
  have hG : x ∈ G n w e f ↔ ((R w f ∩ range x.card).card : ℤ)
      < phi n (L w e) x - (R w e \ L w f).card := by
    rw [G, mem_filter, mem_powerset]
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨hx, by linarith⟩
  have hF : x ∈ F n N w {f} ↔ ((R w f ∩ range x.card).card : ℤ) < phi n (L w f) x := by
    rw [mem_F_one hw hf]; exact and_iff_right hx
  rw [or_assoc, hG, hF, ← lt_max_iff, ← min_principle hw (R_subset hw hf) hk, mem_F hw, mem_F hw]
  simp only [hx, true_and]
  rw [← exists_or]
  refine exists_congr fun m => ?_
  rw [← and_or_left]
  refine and_congr_right fun hm => ?_
  rw [two_deletions hw x hef hf hm]
  have h1 : max 0 ((m : ℤ) + x.card - n) ≤ ht (state w {e} x N) m := by
    rw [one_deletion hw x (hef.trans hf) le_rfl hm, ht_full_final hw hx hm]
    exact le_max_left _ _
  generalize ht (state w {e} x N) m = a at *
  generalize max (phi n (L w f) x) _ - _ = b at *
  generalize max 0 ((m : ℤ) + x.card - n) = c at *
  omega

/-- **Lemma 3 (c)**. -/
lemma eps_eq (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N) :
    eps n N w e f = (G n w e f \ (F n N w {e} ∪ F n N w {f})).card
      - (F n N w {e} ∩ F n N w {f}).card := by
  have h1 := card_union_add_card_inter (F n N w {e}) (F n N w {f})
  have h2 : (F n N w {e, f}).card
      = (F n N w {e} ∪ F n N w {f}).card + (G n w e f \ (F n N w {e} ∪ F n N w {f})).card := by
    rw [F_two hw hef hf, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  unfold eps D
  omega

/-- `χ_e(k) = 1` if `p < k ≤ q` and `0` otherwise, where `p < q` are the lines of `e`. -/
def chi (w : ℕ → ℕ) (e k : ℕ) : ℤ := if lo w e < k ∧ k ≤ hi w e then 1 else 0

lemma card_LR (hw : IsReduced n N w) {e : ℕ} (he : e < N) (k : ℕ) :
    ((L w e ∩ range k).card : ℤ) = (R w e ∩ range k).card + chi w e k := by
  have h := hw.lo_lt_hi he
  have h1 : lo w e ∉ A w (w e) e ∩ range k := fun h => lo_notMem_A e (mem_inter.1 h).1
  have h2 : hi w e ∉ A w (w e) e ∩ range k := fun h => hi_notMem_A e (mem_inter.1 h).1
  rw [L_eq, R_eq, chi]
  by_cases a : lo w e < k <;> by_cases b : hi w e < k
  · rw [insert_inter_of_mem (mem_range.2 a), insert_inter_of_mem (mem_range.2 b),
      card_insert_of_notMem h1, card_insert_of_notMem h2, ite_eq_right (by omega)]; simp
  · rw [insert_inter_of_mem (mem_range.2 a), insert_inter_of_notMem (by simpa using b),
      card_insert_of_notMem h1, ite_eq_left (by omega)]; simp
  · omega
  · rw [insert_inter_of_notMem (by simpa using a), insert_inter_of_notMem (by simpa using b),
      ite_eq_right (by omega)]; simp

/-- **Lemma 3 (a)**, second description. -/
lemma mem_F_one' (hw : IsReduced n N w) {x : Finset ℕ} {e : ℕ} (he : e < N) :
    x ∈ F n N w {e} ↔ x ⊆ range n ∧ (lo w e < x.card ∧ x.card ≤ hi w e) ∧
      phi n (L w e) x = (L w e ∩ range x.card).card := by
  rw [mem_F_one hw he]
  refine and_congr_right fun _ => ?_
  have h1 := card_LR hw he x.card
  have h2 := phi_le n (L w e) x
  unfold chi at h1
  split_ifs at h1 with h
  · simp only [h, and_self, true_and]; omega
  · simp only [h, false_and, iff_false]; omega

/-! ### Lemma 4 -/

/-- The obstruction `ob(k)`. -/
def ob (n : ℕ) (w : ℕ → ℕ) (e f k : ℕ) : ℕ :=
  ((L w f ∩ range k) \ R w e).card + ((R w e ∩ Ico k n) \ L w f).card

/-- **Lemma 4 (a)**. -/
lemma level_a (hw : IsReduced n N w) {x : Finset ℕ} (hx : x ⊆ range n) {e : ℕ} (he : e < N) :
    x ∈ F n N w {e} ↔ chi w e x.card = 1 ∧ delta n (L w e) x = 0 := by
  rw [mem_F_one' hw he, chi, delta]
  simp only [hx, true_and]
  refine and_congr ?_ ⟨fun h => by rw [h, sub_self], fun h => (sub_eq_zero.1 h).symm⟩
  split_ifs with h <;> simp [h]

/-- **Lemma 4 (b)**. -/
lemma level_b (hw : IsReduced n N w) {x : Finset ℕ} (hx : x ⊆ range n) {e f : ℕ} (hef : e < f)
    (hf : f < N) : x ∈ G n w e f ↔
      delta n (L w e) x + ob n w e f x.card < chi w e x.card + chi w f x.card := by
  have hk := card_le_of_subset_range hx
  have h1 := card_LR hw (hef.trans hf) x.card
  have h2 := card_LR hw hf x.card
  have h3 : (R w e \ L w f).card
      = ((R w e ∩ range x.card) \ L w f).card + ((R w e ∩ Ico x.card n) \ L w f).card := by
    rw [← card_union_of_disjoint, ← union_sdiff_distrib, ← inter_union_distrib_left,
      range_union_Ico hk, inter_eq_left.2 (R_subset hw (hef.trans hf))]
    exact ((disj_range_Ico _ _).mono inter_subset_right inter_subset_right).mono
      sdiff_subset sdiff_subset
  have h4 : ((L w f ∩ range x.card) \ R w e).card + (R w e ∩ range x.card).card
      = ((R w e ∩ range x.card) \ L w f).card + (L w f ∩ range x.card).card := by
    have a1 : (L w f ∩ range x.card) \ R w e = (L w f ∩ range x.card) \ (R w e ∩ range x.card) := by
      ext z; simp only [mem_sdiff, mem_inter]; tauto
    have a2 : (R w e ∩ range x.card) \ L w f = (R w e ∩ range x.card) \ (L w f ∩ range x.card) := by
      ext z; simp only [mem_sdiff, mem_inter]; tauto
    rw [a1, a2, card_sdiff_add_card, card_sdiff_add_card, union_comm]
  rw [G, mem_filter, mem_powerset, delta, ob]
  simp only [hx, true_and]
  push_cast
  omega

/-- **Lemma 4 (c)**. -/
lemma level_c (hw : IsReduced n N w) {x : Finset ℕ} (hx : x ⊆ range n) {e f : ℕ} (hef : e < f)
    (hf : f < N) : x ∈ G n w e f \ (F n N w {e} ∪ F n N w {f}) ↔
      chi w f x.card = 1 ∧ ob n w e f x.card = 0 ∧ delta n (L w e) x = chi w e x.card ∧
        x ∉ F n N w {f} := by
  rw [mem_sdiff, mem_union, level_b hw hx hef hf, level_a hw hx (hef.trans hf)]
  have h0 := delta_nonneg n (L w e) x
  have h1 : chi w e x.card = 0 ∨ chi w e x.card = 1 := by unfold chi; split_ifs <;> simp
  have h2 : chi w f x.card = 0 ∨ chi w f x.card = 1 := by unfold chi; split_ifs <;> simp
  by_cases h3 : x ∈ F n N w {f}
  · simp [h3]
  · simp only [h3, or_false, not_false_eq_true, and_true]; omega

/-! ### Lemma 5 -/

/-- Two letters `e < f` are interacting if `G_{ef}` is not contained in `F_e ∪ F_f`. -/
def Interacting (n N : ℕ) (w : ℕ → ℕ) (e f : ℕ) : Prop :=
  ¬ G n w e f ⊆ F n N w {e} ∪ F n N w {f}

/-- If two letters do not interact, then `ε = -|F_e ∩ F_f|`. -/
lemma eps_of_not_interacting (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N)
    (h : ¬ Interacting n N w e f) :
    eps n N w e f = -((F n N w {e} ∩ F n N w {f}).card : ℤ) := by
  rw [eps_eq hw hef hf, sdiff_eq_empty_iff_subset.2 (not_not.1 h)]; simp

/-- A synergistic pair is interacting. -/
lemma interacting_of_pos (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N)
    (h : 0 < eps n N w e f) : Interacting n N w e f := by
  by_contra h'
  rw [eps_of_not_interacting hw hef hf h'] at h
  omega

lemma lo_mem_L (e : ℕ) : lo w e ∈ L w e := by rw [L_eq]; exact mem_insert_self _ _

lemma hi_mem_R (e : ℕ) : hi w e ∈ R w e := by rw [R_eq]; exact mem_insert_self _ _

lemma hi_notMem_L (e : ℕ) : hi w e ∉ L w e := by rw [L, mem_A, pos_hi]; omega

lemma lo_notMem_R (e : ℕ) : lo w e ∉ R w e := by rw [R, mem_A, pos_succ_lo]; omega

/-- `L_e` and `R_e` differ only in the two lines of `e`. -/
lemma mem_L_iff_mem_R {e z : ℕ} (h1 : z ≠ lo w e) (h2 : z ≠ hi w e) : z ∈ L w e ↔ z ∈ R w e := by
  rw [L_eq, R_eq, mem_insert, mem_insert]; simp [h1, h2]

/-- **Lemma 5**. -/
theorem interacting_sides (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N)
    (h : Interacting n N w e f) :
    lo w f ∈ R w e ∧ hi w f ∉ R w e ∧ lo w e ∉ L w f ∧ hi w e ∈ L w f := by
  obtain ⟨x, hxG, hxF⟩ := not_subset.1 h
  have hx : x ⊆ range n := mem_powerset.1 (mem_filter.1 hxG).1
  obtain ⟨h1, h2, h3, h4⟩ := (level_c hw hx hef hf).1 (mem_sdiff.2 ⟨hxG, hxF⟩)
  have he := hef.trans hf
  have hpq := hw.lo_lt_hi he
  have hk : lo w f < x.card ∧ x.card ≤ hi w f := by
    by_contra h'; rw [chi, ite_eq_right h'] at h1; omega
  obtain ⟨h5, h6⟩ := Nat.add_eq_zero_iff.1 h2
  rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h5 h6
  -- the inclusions (incl) of the paper
  have i1 : ∀ z ∈ L w f, z < x.card → z ∈ R w e := fun z hz h =>
    h5 (mem_inter.2 ⟨hz, mem_range.2 h⟩)
  have i2 : ∀ z ∈ R w e, x.card ≤ z → z ∈ L w f := fun z hz h =>
    h6 (mem_inter.2 ⟨hz, mem_Ico.2 ⟨h, mem_range.1 (R_subset hw he hz)⟩⟩)
  refine ⟨i1 _ (lo_mem_L f) hk.1, fun h => hi_notMem_L f (i2 _ h hk.2), ?_⟩
  have hnotF : phi n (L w f) x ≠ (L w f ∩ range x.card).card := fun h =>
    h4 ((mem_F_one' hw hf).2 ⟨hx, hk, h⟩)
  have low : lo w e < x.card → lo w e ∉ L w f := fun h h' => lo_notMem_R e (i1 _ h' h)
  have high : x.card ≤ hi w e → hi w e ∈ L w f := fun h => i2 _ (hi_mem_R e) h
  by_cases c : lo w e < x.card ∧ x.card ≤ hi w e
  · exact ⟨low c.1, high c.2⟩
  · rw [chi, ite_eq_right c] at h3
    have h3 : phi n (L w e) x = (L w e ∩ range x.card).card := by unfold delta at h3; omega
    by_cases c1 : hi w e < x.card
    · refine ⟨low (by omega), ?_⟩
      by_contra hq
      refine hnotF (phi_transfer h3 (fun z hz hzk => ?_) fun z hz hzk => ?_)
      · exact (mem_L_iff_mem_R (fun h => low (by omega) (h ▸ hz)) (fun h => hq (h ▸ hz))).2
          (i1 z hz hzk)
      · exact i2 z ((mem_L_iff_mem_R (by omega) (by omega)).1 hz) hzk
    · refine ⟨fun hp => ?_, high (by omega)⟩
      refine hnotF (phi_transfer h3 (fun z hz hzk => ?_) fun z hz hzk => ?_)
      · exact (mem_L_iff_mem_R (by omega) (by omega)).2 (i1 z hz hzk)
      · by_cases hzp : z = lo w e
        · exact hzp ▸ hp
        · exact i2 z ((mem_L_iff_mem_R hzp fun h => hi_notMem_L e (h ▸ hz)).1 hz) hzk

end OneThird
