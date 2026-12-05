import Mathlib
namespace CrossProverStrip
-- Z records the real parts of the zeros being studied.
theorem reflected_strip (Z : ℝ → Prop) (b : ℝ)
    (symm : ∀ x, Z x → Z (1 - x))
    (upper : ∀ x, Z x → x ≤ b) (x : ℝ) (hx : Z x) :
    1 - b ≤ x ∧ x ≤ b := by
  constructor
  · have := upper (1 - x) (symm x hx); linarith
  · exact upper x hx

theorem quasi_strip (Z : ℝ → Prop)
    (symm : ∀ x, Z x → Z (1 - x))
    (upper : ∀ x, Z x → x ≤ 7/8) (x : ℝ) (hx : Z x) :
    1/8 ≤ x ∧ x ≤ 7/8 ∧ |1/2 - x| ≤ 3/8 ∧ |1/2 - x| < 2/5 := by
  obtain ⟨hl, hu⟩ := reflected_strip Z (7/8) symm upper x hx
  have ha : |1/2 - x| ≤ 3/8 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by linarith, hu, ha, by linarith⟩

theorem decay_improvement :
    1 - (1/2 : ℝ)^2 = 3/4 ∧ 1 - (2/5 : ℝ)^2 = 21/25 ∧
    1 - (1/2 : ℝ)^2 < 1 - (2/5 : ℝ)^2 := by norm_num

-- The hypotheses do not force the real part to equal 1/2.
theorem off_line_example :
    (∀ x : ℝ, (x = 1/8 ∨ x = 7/8) → (1-x = 1/8 ∨ 1-x = 7/8)) ∧
    (∀ x : ℝ, (x = 1/8 ∨ x = 7/8) → x ≤ 7/8) ∧
    (7/8 : ℝ) ≠ 1/2 := by
  constructor
  · intro x hx; rcases hx with rfl | rfl <;> norm_num
  constructor
  · intro x hx; rcases hx with rfl | rfl <;> norm_num
  · norm_num
-- Exercise solution: the same argument for any upper bound b.
theorem centered_strip (Z : ℝ → Prop) (b : ℝ)
    (symm : ∀ x, Z x → Z (1-x)) (upper : ∀ x, Z x → x ≤ b)
    (x : ℝ) (hx : Z x) : |1/2-x| ≤ b-1/2 := by
  obtain ⟨hl, hu⟩ := reflected_strip Z b symm upper x hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem three_quarters_strip (Z : ℝ → Prop)
    (symm : ∀ x, Z x → Z (1-x)) (upper : ∀ x, Z x → x ≤ 3/4)
    (x : ℝ) (hx : Z x) : |1/2-x| ≤ 1/4 := by
  have h := centered_strip Z (3/4) symm upper x hx
  linarith
end CrossProverStrip
