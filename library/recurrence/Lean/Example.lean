import Mathlib
namespace RecurrenceLab
-- P and Q are arbitrary real coefficients, not just Fibonacci's 1 and 1.
theorem recurrence_unique (u v : ℕ → ℝ) (P Q : ℝ)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ n, u (n+2) = P*u (n+1) + Q*u n)
    (hv : ∀ n, v (n+2) = P*v (n+1) + Q*v n) : ∀ n, u n = v n := by
  have pair : ∀ n, u n = v n ∧ u (n+1) = v (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      constructor
      · exact ih.2
      · simpa only [hu, hv, ih.1, ih.2]
  intro n
  exact (pair n).1

theorem zero_initial (u : ℕ → ℝ) (P Q : ℝ)
    (h0 : u 0 = 0) (h1 : u 1 = 0)
    (hu : ∀ n, u (n+2) = P*u (n+1) + Q*u n) : ∀ n, u n = 0 := by
  exact recurrence_unique u (fun _ => 0) P Q h0 h1 hu (by intro n; ring)

theorem scaled_solution (u : ℕ → ℝ) (P Q c : ℝ)
    (hu : ∀ n, u (n+2) = P*u (n+1) + Q*u n) :
    ∀ n, c*u (n+2) = P*(c*u (n+1)) + Q*(c*u n) := by
  intro n
  rw [hu]
  ring
end RecurrenceLab
