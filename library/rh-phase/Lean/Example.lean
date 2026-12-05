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

namespace RHPhase
-- Odd multiples of pi produce a negative phase arbitrarily far out.
theorem cosine_odd (k : ℕ) : Real.cos ((2*(k:ℝ)+1)*Real.pi) = -1 := by
  have heq : (2*(k:ℝ)+1)*Real.pi = Real.pi+(k:ℝ)*(2*Real.pi) := by ring
  rw [heq, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

theorem phase_exists (omega S : ℝ) (hw : 0 < omega) :
    ∃ s : ℝ, S ≤ s ∧ Real.cos (omega*s) = -1 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (S*omega/(2*Real.pi))
  refine ⟨(2*(k:ℝ)+1)*Real.pi/omega, ?_, ?_⟩
  · apply (le_div_iff₀ hw).mpr
    have h := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hk
    nlinarith [Real.pi_pos]
  · have heq : omega*((2*(k:ℝ)+1)*Real.pi/omega) = (2*(k:ℝ)+1)*Real.pi := by
      field_simp
    rw [heq]
    exact cosine_odd k

theorem phase_contradiction (omega S m : ℝ) (q E : ℝ → ℝ)
    (hw : 0 < omega) (hm : 1 ≤ m)
    (hE : ∀ s, S ≤ s → 0 < E s)
    (hq : ∀ s, S ≤ s → q s < 1)
    (hbound : ∀ s, S ≤ s → (-m*Real.cos (omega*s))*E s ≤ q s*E s) : False := by
  obtain ⟨s, hs, hc⟩ := phase_exists omega S hw
  have hb := hbound s hs
  rw [hc] at hb
  have hp := hE s hs
  have hsmall := hq s hs
  nlinarith

theorem normalized_oscillation_impossible (omega S m A C M eps : ℝ)
    (hw : 0 < omega) (hm : 1 ≤ m) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : 0 < M) (heps : 0 < eps)
    (hbound : ∀ s : ℝ, S ≤ s →
      (-m*Real.cos (omega*s))*Real.exp (M*s) ≤
        A*Real.exp ((M-eps)*s)+C*Real.exp (-(3/4)*s)) : False := by
  obtain ⟨T, hT⟩ := RHDecay.rh_normalized_small A C M eps hA hC hM heps
  apply phase_contradiction omega (max S T) m
    (fun s => A*Real.exp (-(eps*s))+C*Real.exp (-((M+3/4)*s)))
    (fun s => Real.exp (M*s)) hw hm
  · intro s _; exact Real.exp_pos _
  · intro s hs; exact hT s ((le_max_right _ _).trans hs)
  · intro s hs
    have hb := hbound s ((le_max_left _ _).trans hs)
    have e1 : Real.exp (-(eps*s))*Real.exp (M*s) = Real.exp ((M-eps)*s) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-((M+3/4)*s))*Real.exp (M*s) = Real.exp (-(3/4)*s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hn : (A*Real.exp (-(eps*s))+C*Real.exp (-((M+3/4)*s)))*Real.exp (M*s) =
        A*Real.exp ((M-eps)*s)+C*Real.exp (-(3/4)*s) := by
      calc
        _ = A*(Real.exp (-(eps*s))*Real.exp (M*s)) +
            C*(Real.exp (-((M+3/4)*s))*Real.exp (M*s)) := by ring
        _ = _ := by rw [e1, e2]
    rw [hn]
    exact hb
end RHPhase
