import OneThird.Failing

/-!
# Three lines, four lines and the one-third theorem

* `three_lines_left`, `three_lines_right`: `ε(ab, ac) ≤ -(b - a)` and `ε(ac, bc) ≤ -(c - b)`
  (the first two bounds of Theorem 5 of the paper);
* `four_lines`: Theorem 6 of the paper;
* `syn_le`: `syn(w) ≤ (n + 1).choose 4`;
* `one_third`: the one-third theorem (Theorem 1 of the paper).
-/

namespace OneThird

open Finset

variable {n N : ℕ} {w : ℕ → ℕ}

/-- Letter `e` exchanges the lines `a` and `b`, where `a` is above `b` before `e`. -/
structure IsLetter (N : ℕ) (w : ℕ → ℕ) (e a b : ℕ) : Prop where
  lt : e < N
  lo : lo w e = a
  hi : hi w e = b

lemma exists_isLetter (hw : IsReduced n N w) {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∃ e, IsLetter N w e a b := by
  obtain ⟨e, h1, h2, h3⟩ := hw.exists_letter hab hb
  exact ⟨e, h1, h2, h3⟩

lemma IsLetter.cross (hw : IsReduced n N w) {e a b : ℕ} (h : IsLetter N w e a b) {t : ℕ}
    (ht' : t ≤ N) : pos w t b < pos w t a ↔ e < t := by
  have h1 := hw.lo_lt_hi h.lt
  have h2 := hw.hi_lt h.lt
  obtain ⟨f, hf, h3, h4, h5⟩ := hw.crossing h1 h2
  have := hw.letter_unique hf h.lt h3 h4
  subst this
  rw [← h.lo, ← h.hi]; exact h5 t ht'

lemma eps_comm (e f : ℕ) : eps n N w e f = eps n N w f e := by
  unfold eps; rw [pair_comm]; ring

/-- Neither order of the two letters is an interacting pair. -/
def NonInter (n N : ℕ) (w : ℕ → ℕ) (e f : ℕ) : Prop :=
  ¬ (e < f ∧ Interacting n N w e f) ∧ ¬ (f < e ∧ Interacting n N w f e)

lemma eps_of_nonInter (hw : IsReduced n N w) {e f : ℕ} (he : e < N) (hf : f < N) (hne : e ≠ f)
    (h : NonInter n N w e f) : eps n N w e f = -((F n N w {e} ∩ F n N w {f}).card : ℤ) := by
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact eps_of_not_interacting hw h1 hf fun h2 => h.1 ⟨h1, h2⟩
  · rw [eps_comm, inter_comm]
    exact eps_of_not_interacting hw h1 he fun h2 => h.2 ⟨h1, h2⟩

/-- Fact (K). -/
lemma range_mem_F (hw : IsReduced n N w) {e a b k : ℕ} (h : IsLetter N w e a b) (h1 : a < k)
    (h2 : k ≤ b) : range k ∈ F n N w {e} := by
  have hb := hw.hi_lt h.lt
  have hk : k ≤ n := by rw [h.hi] at hb; omega
  rw [mem_F_one' hw h.lt, card_range, h.lo, h.hi]
  exact ⟨range_subset_range.2 hk, ⟨h1, h2⟩, phi_range _ hk⟩

lemma le_card_inter (hw : IsReduced n N w) {e f a b a' b' m M : ℕ} (he : IsLetter N w e a b)
    (hf : IsLetter N w f a' b') (h1 : a ≤ m) (h2 : a' ≤ m) (h3 : M ≤ b) (h4 : M ≤ b') :
    M - m ≤ (F n N w {e} ∩ F n N w {f}).card := by
  have h : (Ioc m M).image range ⊆ F n N w {e} ∩ F n N w {f} := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    rw [mem_Ioc] at hk
    exact mem_inter.2 ⟨range_mem_F hw he (by omega) (by omega),
      range_mem_F hw hf (by omega) (by omega)⟩
  have := card_le_card h
  rwa [card_image_of_injective _ (fun a b h => by simpa using congrArg card h), Nat.card_Ioc] at this

/-! ### Three lines -/

/-- `ε(ab, ac) ≤ -(b - a)` for lines `a < b < c`. -/
theorem three_lines_left (hw : IsReduced n N w) {a b c ab ac : ℕ} (hab : a < b) (hbc : b < c)
    (h1 : IsLetter N w ab a b) (h2 : IsLetter N w ac a c) :
    eps n N w ab ac ≤ -((b : ℤ) - a) := by
  have hne : ab ≠ ac := by rintro rfl; have := h1.hi; have := h2.hi; omega
  have hni : NonInter n N w ab ac := by
    constructor
    · rintro ⟨h, hi⟩
      have := (interacting_sides hw h h2.lt hi).1
      rw [h2.lo, ← h1.lo] at this; exact lo_notMem_R _ this
    · rintro ⟨h, hi⟩
      have := (interacting_sides hw h h1.lt hi).1
      rw [h1.lo, ← h2.lo] at this; exact lo_notMem_R _ this
  rw [eps_of_nonInter hw h1.lt h2.lt hne hni]
  have := le_card_inter hw h1 h2 le_rfl le_rfl le_rfl hbc.le
  omega

/-- `ε(ac, bc) ≤ -(c - b)` for lines `a < b < c`. -/
theorem three_lines_right (hw : IsReduced n N w) {a b c ac bc : ℕ} (hab : a < b) (hbc : b < c)
    (h1 : IsLetter N w ac a c) (h2 : IsLetter N w bc b c) :
    eps n N w ac bc ≤ -((c : ℤ) - b) := by
  have hne : ac ≠ bc := by rintro rfl; have := h1.lo; have := h2.lo; omega
  have hni : NonInter n N w ac bc := by
    constructor
    · rintro ⟨h, hi⟩
      have := (interacting_sides hw h h2.lt hi).2.1
      rw [h2.hi, ← h1.hi] at this; exact this (hi_mem_R _)
    · rintro ⟨h, hi⟩
      have := (interacting_sides hw h h1.lt hi).2.1
      rw [h1.hi, ← h2.hi] at this; exact this (hi_mem_R _)
  rw [eps_of_nonInter hw h1.lt h2.lt hne hni]
  have := le_card_inter hw h1 h2 hab.le le_rfl le_rfl le_rfl
  omega

/-! ### Four lines -/

/-- Lemma 5 in terms of positions, for two letters `e = pq` and `f = p'q'` without a common line:
just after `e`, line `p'` is above and `q'` is below both lines of `e`; just before `f`, line `p`
is below and `q` is above both lines of `f`. -/
lemma sides (hw : IsReduced n N w) {e f p q p' q' : ℕ} (he : IsLetter N w e p q)
    (hf : IsLetter N w f p' q') (hef : e < f) (h : Interacting n N w e f) (h1 : p' ≠ q)
    (h2 : q' ≠ p) :
    (pos w (e + 1) p' < pos w (e + 1) p ∧ pos w (e + 1) p' < pos w (e + 1) q) ∧
    (pos w (e + 1) p < pos w (e + 1) q' ∧ pos w (e + 1) q < pos w (e + 1) q') ∧
    (pos w f p' < pos w f p ∧ pos w f q' < pos w f p) ∧
    (pos w f q < pos w f p' ∧ pos w f q < pos w f q') := by
  obtain ⟨s1, s2, s3, s4⟩ := interacting_sides hw hef hf.lt h
  have a1 := pos_succ_lo (w := w) e
  have a2 := pos_succ_hi (w := w) e
  have a3 := pos_lo (w := w) f
  have a4 := pos_hi (w := w) f
  rw [R, mem_A] at s1 s2
  rw [L, mem_A] at s3 s4
  have b1 : pos w (e + 1) p' ≠ pos w (e + 1) q := by rwa [Ne, pos_inj]
  have b2 : pos w (e + 1) q' ≠ pos w (e + 1) p := by rwa [Ne, pos_inj]
  have b3 : pos w f p' ≠ pos w f q := by rwa [Ne, pos_inj]
  have b4 : pos w f q' ≠ pos w f p := by rwa [Ne, pos_inj]
  rw [he.lo] at a1 s3
  rw [he.hi] at a2 s4
  rw [hf.lo] at a3 s1
  rw [hf.hi] at a4 s2
  omega

section Four

variable {a b c d ab ac ad bc bd cd : ℕ}

/-- The six letters of four lines `a < b < c < d`. -/
structure Six (n N : ℕ) (w : ℕ → ℕ) (a b c d ab ac ad bc bd cd : ℕ) : Prop where
  hab : a < b
  hbc : b < c
  hcd : c < d
  hd : d < n
  ab : IsLetter N w ab a b
  ac : IsLetter N w ac a c
  ad : IsLetter N w ad a d
  bc : IsLetter N w bc b c
  bd : IsLetter N w bd b d
  cd : IsLetter N w cd c d

lemma exists_six (hw : IsReduced n N w) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n) :
    ∃ ab ac ad bc bd cd, Six n N w a b c d ab ac ad bc bd cd := by
  obtain ⟨ab, h1⟩ := exists_isLetter hw hab (by omega)
  obtain ⟨ac, h2⟩ := exists_isLetter hw (hab.trans hbc) (by omega)
  obtain ⟨ad, h3⟩ := exists_isLetter hw (hab.trans (hbc.trans hcd)) hd
  obtain ⟨bc, h4⟩ := exists_isLetter hw hbc (by omega)
  obtain ⟨bd, h5⟩ := exists_isLetter hw (hbc.trans hcd) hd
  obtain ⟨cd, h6⟩ := exists_isLetter hw hcd hd
  exact ⟨ab, ac, ad, bc, bd, cd, hab, hbc, hcd, hd, h1, h2, h3, h4, h5, h6⟩

variable (hw : IsReduced n N w) (h : Six n N w a b c d ab ac ad bc bd cd)
include hw h

lemma Six.cross {t : ℕ} (ht' : t ≤ N) :
    (pos w t b < pos w t a ↔ ab < t) ∧ (pos w t c < pos w t a ↔ ac < t) ∧
    (pos w t d < pos w t a ↔ ad < t) ∧ (pos w t c < pos w t b ↔ bc < t) ∧
    (pos w t d < pos w t b ↔ bd < t) ∧ (pos w t d < pos w t c ↔ cd < t) :=
  ⟨h.ab.cross hw ht', h.ac.cross hw ht', h.ad.cross hw ht', h.bc.cross hw ht',
    h.bd.cross hw ht', h.cd.cross hw ht'⟩

/-- Lemma 6 (a): the pair `{ab, cd}` is not interacting. -/
lemma Six.nonInter_ab_cd : NonInter n N w ab cd := by
  have := h.hab; have := h.hbc; have := h.hcd
  constructor
  · rintro ⟨hlt, hi⟩
    have s := sides hw h.ab h.cd hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.ab.lt)
    have c2 := h.cross hw h.cd.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega
  · rintro ⟨hlt, hi⟩
    have s := sides hw h.cd h.ab hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.cd.lt)
    have c2 := h.cross hw h.ab.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega

/-- The orders forced by an interaction of `ac` and `bd` (Lemma 6 (b)). -/
lemma Six.orders_ac_bd (hi : ¬ NonInter n N w ac bd) :
    (ab < bc ∧ ac < cd) ∨ (bc < ab ∧ cd < ac) := by
  have := h.hab; have := h.hbc; have := h.hcd
  rw [NonInter, not_and_or, not_not, not_not] at hi
  rcases hi with ⟨hlt, hi⟩ | ⟨hlt, hi⟩
  · have s := sides hw h.ac h.bd hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.ac.lt)
    have c2 := h.cross hw h.bd.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega
  · have s := sides hw h.bd h.ac hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.bd.lt)
    have c2 := h.cross hw h.ac.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega

/-- The orders forced by an interaction of `ad` and `bc` (Lemma 6 (c)). -/
lemma Six.orders_ad_bc (hi : ¬ NonInter n N w ad bc) :
    (ab < bc ∧ cd < ac) ∨ (bc < ab ∧ ac < cd) := by
  have := h.hab; have := h.hbc; have := h.hcd
  rw [NonInter, not_and_or, not_not, not_not] at hi
  have c0 := h.cross hw h.ac.lt.le
  have c3 := h.cross hw (Nat.succ_le_of_lt h.ac.lt)
  simp only [Nat.succ_eq_add_one] at c3
  rcases hi with ⟨hlt, hi⟩ | ⟨hlt, hi⟩
  · have s := sides hw h.ad h.bc hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.ad.lt)
    have c2 := h.cross hw h.bc.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega
  · have s := sides hw h.bc h.ad hlt hi (by omega) (by omega)
    have c1 := h.cross hw (Nat.succ_le_of_lt h.bc.lt)
    have c2 := h.cross hw h.ad.lt.le
    simp only [Nat.succ_eq_add_one] at c1
    omega

/-- `{ac, bd}` and `{ad, bc}` are not both interacting. -/
lemma Six.not_both : NonInter n N w ac bd ∨ NonInter n N w ad bc := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 := h.orders_ac_bd hw hcon.1
  have h2 := h.orders_ad_bc hw hcon.2
  omega

lemma Six.eps_ab_cd : eps n N w ab cd = 0 := by
  have := h.hab; have := h.hbc; have := h.hcd
  have hne : ab ≠ cd := by rintro rfl; have := h.ab.lo; have := h.cd.lo; omega
  rw [eps_of_nonInter hw h.ab.lt h.cd.lt hne (h.nonInter_ab_cd hw)]
  have : F n N w {ab} ∩ F n N w {cd} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, mem_F_one' hw h.ab.lt, mem_F_one' hw h.cd.lt, h.ab.hi, h.cd.lo] at hx
    omega
  rw [this]; simp

lemma Six.eps_ac_bd_or : eps n N w ac bd ≤ -((c : ℤ) - b) ∨ eps n N w ad bc ≤ -((c : ℤ) - b) := by
  have h1 := h.hab; have h2 := h.hbc; have h3 := h.hcd
  rcases h.not_both hw with hi | hi
  · left
    have hne : ac ≠ bd := by rintro rfl; have := h.ac.lo; have := h.bd.lo; omega
    rw [eps_of_nonInter hw h.ac.lt h.bd.lt hne hi]
    have := le_card_inter hw h.ac h.bd h1.le le_rfl le_rfl h3.le
    omega
  · right
    have hne : ad ≠ bc := by rintro rfl; have := h.ad.lo; have := h.bc.lo; omega
    rw [eps_of_nonInter hw h.ad.lt h.bc.lt hne hi]
    have := le_card_inter hw h.ad h.bc h1.le le_rfl h3.le le_rfl
    omega

end Four

/-- **Theorem 6** of the paper. For lines `a < b < c < d`, `ε(ab, cd) = 0`, and at least one of
`ε(ac, bd)` and `ε(ad, bc)` is at most `-(c - b) < 0`. -/
theorem four_lines (hw : IsReduced n N w) {a b c d ab ac ad bc bd cd : ℕ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < n) (h1 : IsLetter N w ab a b)
    (h2 : IsLetter N w ac a c) (h3 : IsLetter N w ad a d) (h4 : IsLetter N w bc b c)
    (h5 : IsLetter N w bd b d) (h6 : IsLetter N w cd c d) :
    eps n N w ab cd = 0 ∧
      (eps n N w ac bd ≤ -((c : ℤ) - b) ∨ eps n N w ad bc ≤ -((c : ℤ) - b)) :=
  have h : Six n N w a b c d ab ac ad bc bd cd := ⟨hab, hbc, hcd, hd, h1, h2, h3, h4, h5, h6⟩
  ⟨h.eps_ab_cd hw, h.eps_ac_bd_or hw⟩

/-! ### The count -/

/-- The set of lines of two letters. -/
def lines (w : ℕ → ℕ) (e f : ℕ) : Finset ℕ := {lo w e, hi w e, lo w f, hi w f}

/-- The two letters are `ab` and `bc`, in some order. -/
def Type3 (w : ℕ → ℕ) (e f a b c : ℕ) : Prop :=
  (lo w e = a ∧ hi w e = b ∧ lo w f = b ∧ hi w f = c) ∨
  (lo w e = b ∧ hi w e = c ∧ lo w f = a ∧ hi w f = b)

/-- The two letters are `ac` and `bd`, in some order. -/
def Type4 (w : ℕ → ℕ) (e f a b c d : ℕ) : Prop :=
  (lo w e = a ∧ hi w e = c ∧ lo w f = b ∧ hi w f = d) ∨
  (lo w e = b ∧ hi w e = d ∧ lo w f = a ∧ hi w f = c)

/-- The two letters are `ad` and `bc`, in some order. -/
def Type4' (w : ℕ → ℕ) (e f a b c d : ℕ) : Prop :=
  (lo w e = a ∧ hi w e = d ∧ lo w f = b ∧ hi w f = c) ∨
  (lo w e = b ∧ hi w e = c ∧ lo w f = a ∧ hi w f = d)

/-- A synergistic pair with a common line has the form `{ab, bc}`, and one without a common line
has the form `{ac, bd}` or `{ad, bc}`. -/
lemma classify (hw : IsReduced n N w) {e f : ℕ} (hef : e < f) (hf : f < N)
    (hpos : 0 < eps n N w e f) :
    (∃ a b c, a < b ∧ b < c ∧ c < n ∧ lines w e f = {a, b, c} ∧ Type3 w e f a b c) ∨
    (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lines w e f = {a, b, c, d} ∧
      (Type4 w e f a b c d ∨ Type4' w e f a b c d)) := by
  have he := hef.trans hf
  have hint := interacting_of_pos hw hef hf hpos
  obtain ⟨s1, s2, -, -⟩ := interacting_sides hw hef hf hint
  have n1 : lo w e ≠ lo w f := fun h => lo_notMem_R e (h ▸ s1)
  have n2 : hi w e ≠ hi w f := fun h => s2 (h ▸ hi_mem_R e)
  have l1 := hw.lo_lt_hi he
  have l2 := hw.lo_lt_hi hf
  have m1 := hw.hi_lt he
  have m2 := hw.hi_lt hf
  have L1 : IsLetter N w e (lo w e) (hi w e) := ⟨he, rfl, rfl⟩
  have L2 : IsLetter N w f (lo w f) (hi w f) := ⟨hf, rfl, rfl⟩
  by_cases c1 : hi w e = lo w f
  · refine Or.inl ⟨lo w e, hi w e, hi w f, l1, by omega, m2, ?_, Or.inl ⟨rfl, rfl, c1.symm, rfl⟩⟩
    ext z; simp only [lines, mem_insert, mem_singleton]; omega
  by_cases c2 : hi w f = lo w e
  · refine Or.inl ⟨lo w f, hi w f, hi w e, l2, by omega, m1, ?_, Or.inr ⟨c2.symm, rfl, rfl, rfl⟩⟩
    ext z; simp only [lines, mem_insert, mem_singleton]; omega
  right
  rcases lt_or_gt_of_ne n1 with o | o
  · rcases lt_or_gt_of_ne c1 with o1 | o1
    · exfalso
      obtain ⟨x1, x2, x3, x4, x5, x6, h⟩ := exists_six hw l1 o1 l2 m2
      have y1 := hw.letter_unique h.ab.lt he h.ab.lo h.ab.hi
      have y2 := hw.letter_unique h.cd.lt hf h.cd.lo h.cd.hi
      have := h.eps_ab_cd hw
      rw [y1, y2] at this; omega
    · rcases lt_or_gt_of_ne n2 with o2 | o2
      · refine ⟨_, _, _, _, o, o1, o2, m2, ?_, Or.inl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
        ext z; simp only [lines, mem_insert, mem_singleton]; omega
      · refine ⟨_, _, _, _, o, l2, o2, m1, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
        ext z; simp only [lines, mem_insert, mem_singleton]; omega
  · rcases lt_or_gt_of_ne c2 with o1 | o1
    · exfalso
      obtain ⟨x1, x2, x3, x4, x5, x6, h⟩ := exists_six hw l2 o1 l1 m1
      have y1 := hw.letter_unique h.ab.lt hf h.ab.lo h.ab.hi
      have y2 := hw.letter_unique h.cd.lt he h.cd.lo h.cd.hi
      have := h.eps_ab_cd hw
      rw [y1, y2, eps_comm] at this; omega
    · rcases lt_or_gt_of_ne n2 with o2 | o2
      · refine ⟨_, _, _, _, o, l1, o2, m2, ?_, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
        ext z; simp only [lines, mem_insert, mem_singleton]; omega
      · refine ⟨_, _, _, _, o, o1, o2, m1, ?_, Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
        ext z; simp only [lines, mem_insert, mem_singleton]; omega

lemma sorted3_unique {a b c a' b' c' : ℕ} (h1 : a < b) (h2 : b < c) (h1' : a' < b')
    (h2' : b' < c') (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have k := fun z => Finset.ext_iff.1 h z
  simp only [mem_insert, mem_singleton] at k
  have k1 := k a; have k2 := k b; have k3 := k c
  have k4 := k a'; have k5 := k b'; have k6 := k c'
  have ha : a = a' := by omega
  have hc : c = c' := by omega
  refine ⟨ha, ?_, hc⟩
  omega

lemma sorted4_unique {a b c d a' b' c' d' : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h1' : a' < b') (h2' : b' < c') (h3' : c' < d')
    (h : ({a, b, c, d} : Finset ℕ) = {a', b', c', d'}) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have k := fun z => Finset.ext_iff.1 h z
  simp only [mem_insert, mem_singleton] at k
  have k1 := k a; have k2 := k b; have k3 := k c; have k4 := k d
  have k1' := k a'; have k2' := k b'; have k3' := k c'; have k4' := k d'
  have ha : a = a' := by clear k2 k3 k4 k2' k3' k4'; omega
  have hd : d = d' := by clear k1 k2 k3 k1' k2' k3'; omega
  have hb : b = b' := by clear k1 k3 k4 k1' k3' k4'; omega
  have hc : c = c' := by clear k1 k2 k4 k1' k2' k4'; omega
  exact ⟨ha, hb, hc, hd⟩

lemma card3 {a b c : ℕ} (h1 : a < b) (h2 : b < c) : ({a, b, c} : Finset ℕ).card = 3 :=
  card_eq_three.2 ⟨a, b, c, by omega, by omega, by omega, rfl⟩

lemma card4 {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  rw [card_insert_of_notMem, card3 h2 h3]
  simp only [mem_insert, mem_singleton]; omega

/-- Two pairs of letters with the same lines in the same roles are equal. -/
lemma same_pair (hw : IsReduced n N w) {e f e' f' p q p' q' : ℕ} (hef : e < f) (hf : f < N)
    (hef' : e' < f') (hf' : f' < N)
    (h : (lo w e = p ∧ hi w e = q ∧ lo w f = p' ∧ hi w f = q') ∨
      (lo w e = p' ∧ hi w e = q' ∧ lo w f = p ∧ hi w f = q))
    (h' : (lo w e' = p ∧ hi w e' = q ∧ lo w f' = p' ∧ hi w f' = q') ∨
      (lo w e' = p' ∧ hi w e' = q' ∧ lo w f' = p ∧ hi w f' = q)) : e = e' ∧ f = f' := by
  have u := fun {x y : ℕ} (hx : x < N) (hy : y < N) => hw.letter_unique (e := x) (f := y) hx hy
  have he := hef.trans hf
  have he' := hef'.trans hf'
  rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases h' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · exact ⟨u he he' (by omega) (by omega), u hf hf' (by omega) (by omega)⟩
  · have := u he hf' (by omega) (by omega)
    have := u hf he' (by omega) (by omega)
    omega
  · have := u he hf' (by omega) (by omega)
    have := u hf he' (by omega) (by omega)
    omega
  · exact ⟨u he he' (by omega) (by omega), u hf hf' (by omega) (by omega)⟩

/-- `{ac, bd}` and `{ad, bc}` are not both synergistic. -/
lemma not_both_types (hw : IsReduced n N w) {e f e' f' a b c d : ℕ} (hef : e < f) (hf : f < N)
    (hef' : e' < f') (hf' : f' < N) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n)
    (h : Type4 w e f a b c d) (h' : Type4' w e' f' a b c d) (hp : 0 < eps n N w e f)
    (hp' : 0 < eps n N w e' f') : False := by
  obtain ⟨x1, x2, x3, x4, x5, x6, h6⟩ := exists_six hw hab hbc hcd hd
  have key := h6.eps_ac_bd_or hw
  have he := hef.trans hf
  have he' := hef'.trans hf'
  have k1 : 0 < eps n N w x2 x5 := by
    rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rwa [hw.letter_unique h6.ac.lt he (by rw [h6.ac.lo, a1]) (by rw [h6.ac.hi, a2]),
        hw.letter_unique h6.bd.lt hf (by rw [h6.bd.lo, a3]) (by rw [h6.bd.hi, a4])]
    · rwa [hw.letter_unique h6.ac.lt hf (by rw [h6.ac.lo, a3]) (by rw [h6.ac.hi, a4]),
        hw.letter_unique h6.bd.lt he (by rw [h6.bd.lo, a1]) (by rw [h6.bd.hi, a2]), eps_comm]
  have k2 : 0 < eps n N w x3 x4 := by
    rcases h' with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rwa [hw.letter_unique h6.ad.lt he' (by rw [h6.ad.lo, a1]) (by rw [h6.ad.hi, a2]),
        hw.letter_unique h6.bc.lt hf' (by rw [h6.bc.lo, a3]) (by rw [h6.bc.hi, a4])]
    · rwa [hw.letter_unique h6.ad.lt hf' (by rw [h6.ad.lo, a3]) (by rw [h6.ad.hi, a4]),
        hw.letter_unique h6.bc.lt he' (by rw [h6.bc.lo, a1]) (by rw [h6.bc.hi, a2]), eps_comm]
  omega

/-- A set of lines contains at most one synergistic pair that uses all of its lines. -/
lemma lines_injective (hw : IsReduced n N w) {e f e' f' : ℕ} (hef : e < f) (hf : f < N)
    (hef' : e' < f') (hf' : f' < N) (hp : 0 < eps n N w e f) (hp' : 0 < eps n N w e' f')
    (h : lines w e f = lines w e' f') : e = e' ∧ f = f' := by
  rcases classify hw hef hf hp with ⟨a, b, c, h1, h2, h3, hU, hT⟩ |
      ⟨a, b, c, d, h1, h2, h3, h4, hU, hT⟩ <;>
    rcases classify hw hef' hf' hp' with ⟨a', b', c', h1', h2', h3', hU', hT'⟩ |
      ⟨a', b', c', d', h1', h2', h3', h4', hU', hT'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := sorted3_unique h1 h2 h1' h2' (hU ▸ hU' ▸ h)
    exact same_pair hw hef hf hef' hf' hT hT'
  · have := congrArg card h
    rw [hU, hU', card3 h1 h2, card4 h1' h2' h3'] at this; omega
  · have := congrArg card h
    rw [hU, hU', card4 h1 h2 h3, card3 h1' h2'] at this; omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := sorted4_unique h1 h2 h3 h1' h2' h3' (hU ▸ hU' ▸ h)
    rcases hT with hT | hT <;> rcases hT' with hT' | hT'
    · exact same_pair hw hef hf hef' hf' hT hT'
    · exact (not_both_types hw hef hf hef' hf' h1 h2 h3 h4 hT hT' hp hp').elim
    · exact (not_both_types hw hef' hf' hef hf h1 h2 h3 h4 hT' hT hp' hp).elim
    · exact same_pair hw hef hf hef' hf' hT hT'

/-- The bound `syn(w) ≤ (n + 1).choose 4`. -/
theorem syn_le (hw : IsReduced n N w) : syn n N w ≤ (n + 1).choose 4 := by
  have hmem : ∀ u ∈ (pairs N).filter fun u => 0 < eps n N w u.1 u.2,
      u.1 < u.2 ∧ u.2 < N ∧ 0 < eps n N w u.1 u.2 := by
    intro u hu
    simp only [pairs, mem_filter, mem_product, mem_range] at hu
    exact ⟨hu.1.2, hu.1.1.2, hu.2⟩
  have h1 : syn n N w ≤ (powersetCard 3 (range n) ∪ powersetCard 4 (range n)).card := by
    refine card_le_card_of_injOn (fun u => lines w u.1 u.2) ?_ ?_
    · intro u hu
      obtain ⟨a1, a2, a3⟩ := hmem u hu
      rw [mem_coe, mem_union, mem_powersetCard, mem_powersetCard]
      rcases classify hw a1 a2 a3 with ⟨a, b, c, h1, h2, h3, hU, -⟩ |
        ⟨a, b, c, d, h1, h2, h3, h4, hU, -⟩
      · left
        simp only [hU]
        refine ⟨fun z hz => ?_, card3 h1 h2⟩
        simp only [mem_insert, mem_singleton] at hz
        rw [mem_range]; omega
      · right
        simp only [hU]
        refine ⟨fun z hz => ?_, card4 h1 h2 h3⟩
        simp only [mem_insert, mem_singleton] at hz
        rw [mem_range]; omega
    · intro u hu v hv huv
      obtain ⟨a1, a2, a3⟩ := hmem u hu
      obtain ⟨b1, b2, b3⟩ := hmem v hv
      obtain ⟨c1, c2⟩ := lines_injective hw a1 a2 b1 b2 a3 b3 huv
      exact Prod.ext c1 c2
  refine h1.trans ((card_union_le _ _).trans ?_)
  rw [card_powersetCard, card_powersetCard, card_range, Nat.choose_succ_succ' n 3]

/-! ### The number of pairs -/

lemma card_pairs (N : ℕ) : (pairs N).card = N.choose 2 := by
  have : (pairs N).card = (powersetCard 2 (range N)).card := by
    refine card_bij (fun u _ => {u.1, u.2}) ?_ ?_ ?_
    · intro u hu
      simp only [pairs, mem_filter, mem_product, mem_range] at hu
      rw [mem_powersetCard]
      refine ⟨fun z hz => ?_, card_pair hu.2.ne⟩
      simp only [mem_insert, mem_singleton] at hz
      rw [mem_range]; omega
    · intro u hu v hv h
      simp only [pairs, mem_filter, mem_product, mem_range] at hu hv
      have k := fun z => Finset.ext_iff.1 h z
      simp only [mem_insert, mem_singleton] at k
      have k1 := k u.1; have k2 := k u.2; have k3 := k v.1; have k4 := k v.2
      exact Prod.ext (by omega) (by omega)
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hs.2
      have ha : a < N := mem_range.1 (hs.1 (by simp))
      have hb : b < N := mem_range.1 (hs.1 (by simp))
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), by simp [pairs, ha, hb, h], rfl⟩
      · exact ⟨(b, a), by simp [pairs, ha, hb, h], pair_comm _ _⟩
  rw [this, card_powersetCard, card_range]

/-- `C(C(n, 2), 2) = 3 C(n + 1, 4)`. -/
lemma choose_identity (n : ℕ) : (n.choose 2).choose 2 = 3 * (n + 1).choose 4 := by
  have two : ∀ m : ℕ, m.choose 2 * 2 = m * (m - 1) := fun m => by
    have := Nat.choose_succ_right_eq m 1
    simpa using this
  rcases n with _ | _ | m
  · rfl
  · rfl
  · have a1 := two (m + 2)
    have a2 := two ((m + 2).choose 2)
    have a3 := two (m + 3)
    have a4 := Nat.choose_succ_right_eq (m + 3) 2
    have a5 := Nat.choose_succ_right_eq (m + 3) 3
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 3 - 1 = m + 2 := by omega
    have e3 : m + 3 - 2 = m + 1 := by omega
    have e4 : m + 3 - 3 = m := by omega
    rw [e1] at a1
    rw [e2] at a3
    norm_num only [e3] at a4
    norm_num only [e4] at a5
    have hpos : 1 ≤ (m + 2).choose 2 := Nat.choose_pos (by omega)
    obtain ⟨s, hs⟩ : ∃ s, (m + 2).choose 2 = s + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
    rw [hs] at a1 a2 ⊢
    rw [Nat.add_sub_cancel] at a2
    have e5 : m + 1 + 1 + 1 = m + 3 := by omega
    rw [e5]
    generalize (s + 1).choose 2 = X at *
    generalize (m + 3).choose 4 = Y at *
    generalize (m + 3).choose 3 = Z at *
    generalize (m + 3).choose 2 = V at *
    zify at *
    have b1 : (s : ℤ) * 2 = m * (m + 3) := by linarith
    have b2 : Z * 3 * 2 = ((m : ℤ) + 3) * (m + 2) * (m + 1) := by rw [a4]; linear_combination (m + 1 : ℤ) * a3
    have b3 : Y * 4 * 6 = ((m : ℤ) + 3) * (m + 2) * (m + 1) * m := by
      rw [a5]; linear_combination (m : ℤ) * b2
    have b4 : X * 8 = ((m : ℤ) + 2) * (m + 1) * (m * (m + 3)) := by
      linear_combination 4 * a2 + 2 * (s : ℤ) * a1 + ((m : ℤ) + 2) * (m + 1) * b1
    linarith

/-- **The one-third theorem.** In every reduced word of the longest permutation, at most one third
of the pairs of letters are synergistic. -/
theorem one_third (hw : IsReduced n N w) : 3 * syn n N w ≤ (pairs N).card := by
  rw [card_pairs, hw.length_eq, choose_identity]
  have := syn_le hw
  rw [hw.length_eq] at this
  omega

end OneThird
