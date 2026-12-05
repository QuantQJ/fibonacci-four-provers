import Mathlib
namespace RHDecay
-- Explicit epsilon estimate for a weighted decaying real exponential.
theorem decay_after (A rate eta s : ℝ) (_hA : 0 ≤ A)
    (hr : 0 < rate) (he : 0 < eta) (hs : (A/eta)/rate ≤ s) :
    A * Real.exp (-(rate*s)) < eta := by
  have h1 : A/eta ≤ s*rate := (div_le_iff₀ hr).mp hs
  have h2 : A ≤ s*rate*eta := (div_le_iff₀ he).mp h1
  have h3 := Real.add_one_le_exp (rate*s)
  have h4 : A < eta * Real.exp (rate*s) := by nlinarith
  have h5 := mul_lt_mul_of_pos_right h4 (Real.exp_pos (-(rate*s)))
  have hprod : Real.exp (rate*s) * Real.exp (-(rate*s)) = 1 := by
    rw [← Real.exp_add]; simp
  simpa only [mul_assoc, hprod, mul_one] using h5

theorem two_term_decay (A C r d eta : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hr : 0 < r) (hd : 0 < d) (he : 0 < eta) :
    ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      A*Real.exp (-(r*s)) + C*Real.exp (-(d*s)) < eta := by
  refine ⟨max ((A/(eta/2))/r) ((C/(eta/2))/d), ?_⟩
  intro s hs
  have hhalf : 0 < eta/2 := by linarith
  have h1 := decay_after A r (eta/2) s hA hr hhalf ((le_max_left _ _).trans hs)
  have h2 := decay_after C d (eta/2) s hC hd hhalf ((le_max_right _ _).trans hs)
  linarith

theorem rh_normalized_small (A C M eps : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : 0 < M) (heps : 0 < eps) :
    ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      A*Real.exp (-(eps*s)) + C*Real.exp (-((M+3/4)*s)) < 1 := by
  exact two_term_decay A C eps (M+3/4) 1 hA hC heps (by linarith) (by norm_num)

theorem tail_contradiction (A C M eps : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : 0 < M) (heps : 0 < eps) :
    ∃ T : ℝ, ∀ s m E : ℝ, T ≤ s → 1 ≤ m → 0 < E →
      m*E ≤ (A*Real.exp (-(eps*s)) + C*Real.exp (-((M+3/4)*s)))*E → False := by
  obtain ⟨T, hT⟩ := rh_normalized_small A C M eps hA hC hM heps
  refine ⟨T, ?_⟩
  intro s m E hs hm hE hbound
  have hsmall := hT s hs
  nlinarith
end RHDecay
