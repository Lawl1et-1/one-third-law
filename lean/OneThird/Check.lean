import OneThird.Bubble

/-! The main statements, and the axioms they rest on (the three standard ones of Lean). -/

open OneThird

example {n N : ℕ} {w : ℕ → ℕ} (hw : IsReduced n N w) :
    3 * syn n N w ≤ (pairs N).card ∧ syn n N w ≤ (n + 1).choose 4 ∧ N = n.choose 2 :=
  ⟨one_third hw, syn_le hw, hw.length_eq⟩

/-- info: 'OneThird.one_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_third

/-- info: 'OneThird.syn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms syn_le

/-- info: 'OneThird.four_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms four_lines

/-- info: 'OneThird.three_lines_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_lines_left

/-- info: 'OneThird.three_lines_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_lines_right

/-- info: 'OneThird.height_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms height_formula

/-- info: 'OneThird.interacting_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interacting_sides

example {n : ℕ} (hn : 3 ≤ n) : ∃ N w, IsReduced n N w ∧ syn n N w = (n + 1).choose 4 ∧
    3 * syn n N w = (pairs N).card ∧ 0 < syn n N w := sharpness hn

/-- info: 'OneThird.three_lines_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three_lines_middle

/-- info: 'OneThird.bubble_isReduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bubble_isReduced

/-- info: 'OneThird.bubble_syn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bubble_syn

/-- info: 'OneThird.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sharpness

/-- info: 'OneThird.bubble_F_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bubble_F_eq

/-- info: 'OneThird.bubble_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bubble_D

/-- info: 'OneThird.bubble_D_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bubble_D_pass
