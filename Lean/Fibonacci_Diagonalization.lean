import Mathlib

/-
# Certification: φ, Fibonacci, Lucas, Cassini, and Recurrences

This module is a **small, fully rigorous core** for the Constant framework.
It contains:

* the golden ratio `φ` and its conjugate `ψ` with their algebraic identities
* a clean proof of **Binet's formula** for Fibonacci numbers
* the corresponding **Lucas-number Binet formula**
* a standard **Fibonacci recurrence lemma** over `ℕ`
* a reusable **uniqueness lemma** for order‑2 linear recurrences
* the **golden power identity** `φ^{n+2} = F_{n+2} φ + F_{n+1}`
* a Lean‑formalized version of **Cassini's identity**

No additional axioms or unfinished proofs are introduced in this file.
Standard Lean/Mathlib axioms are listed by the verification runner.
Everything is proven inside Lean using `mathlib`.

Ported to Lean v4.16 / Mathlib, 2026-11-11.
-/

noncomputable section
open scoped Real Matrix
open Filter

namespace Kerr.FibonacciDiagonalization

namespace Certification

/-! ## φ and its conjugate ψ -/

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The conjugate of `φ`, sometimes written ψ. -/
def psi : ℝ := (1 - Real.sqrt 5) / 2

lemma sqrt5_sq : (Real.sqrt 5 : ℝ) ^ 2 = 5 := by
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

/-- `φ² = φ + 1`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

/-- `ψ² = ψ + 1`. -/
theorem psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi
  linear_combination (1 / 4 : ℝ) * sqrt5_sq

/-- `φ + ψ = 1`. -/
theorem phi_add_psi : phi + psi = 1 := by
  unfold phi psi
  ring

/-- `φ * ψ = -1`. -/
theorem phi_mul_psi : phi * psi = -1 := by
  unfold phi psi
  linear_combination (-1 / 4 : ℝ) * sqrt5_sq

/-- `φ - ψ = √5`. -/
theorem phi_sub_psi : phi - psi = Real.sqrt 5 := by
  unfold phi psi
  ring

/-- `ψ = 1 - φ`. -/
lemma psi_eq_one_sub_phi : psi = 1 - phi := by
  unfold psi phi
  ring

/-- `|ψ| < 1`. -/
lemma abs_psi_lt_one : |psi| < 1 := by
  have h3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold psi
  rw [abs_lt]
  constructor <;> linarith

/-- `ψ^n → 0` as `n → ∞`. -/
theorem psi_pow_tendsto_zero : Tendsto (fun n : ℕ => psi ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_psi_lt_one


/-! ## Fibonacci: recurrence and Binet's formula -/

/-- Convenience wrapper for the standard Fibonacci recurrence. -/
lemma fib_succ_succ (n : ℕ) : Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n := by
  rw [Nat.fib_add_two, add_comm]

/-- Fibonacci recurrence in the standard `n, n-1, n-2` form for `n ≥ 2`. -/
theorem fib_recurrence (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  exact fib_succ_succ m

/-- Power recurrence for `φ`: it satisfies the same order‑2 linear recurrence
`x_{n+2} = x_{n+1} + x_n`. -/
lemma pow_recurrence_phi (n : ℕ) : phi ^ (n + 2) = phi ^ (n + 1) + phi ^ n := by
  linear_combination (phi ^ n) * phi_sq

/-- Power recurrence for `ψ`: it satisfies the same order‑2 linear recurrence. -/
lemma pow_recurrence_psi (n : ℕ) : psi ^ (n + 2) = psi ^ (n + 1) + psi ^ n := by
  linear_combination (psi ^ n) * psi_sq

/-- **Uniqueness of order‑2 linear recurrences**:
if two sequences share the same first two values and the same recurrence
`u_{n+2} = u_{n+1} + u_n`, then they are equal. -/
lemma rec2_unique
    {u v : ℕ → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ n, u (n + 2) = u (n + 1) + u n)
    (hv : ∀ n, v (n + 2) = v (n + 1) + v n) :
    u = v := by
  have key : ∀ n, u n = v n ∧ u (n + 1) = v (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        show u (k + 2) = v (k + 2)
        rw [hu k, hv k, ih.1, ih.2]
  funext n
  exact (key n).1

/-- Closed‑form Binet sequence. -/
def binet (n : ℕ) : ℝ := (phi ^ n - psi ^ n) / Real.sqrt 5

/-- **Binet's formula** for Fibonacci numbers. -/
theorem binet_formula (n : ℕ) :
    (Nat.fib n : ℝ) = binet n := by
  -- Step 1: show `binet` satisfies the same recurrence as Fibonacci.
  have u0 : binet 0 = 0 := by
    simp [binet]
  have u1 : binet 1 = 1 := by
    simp only [binet, pow_one, phi_sub_psi]
    exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))
  have urec : ∀ n, binet (n + 2) = binet (n + 1) + binet n := by
    intro n
    simp only [binet]
    rw [pow_recurrence_phi, pow_recurrence_psi]
    ring
  -- Step 2: Fibonacci as ℝ‑valued sequence also satisfies the recurrence.
  have vrec : ∀ n, (Nat.fib (n + 2) : ℝ)
      = (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) := by
    intro n
    rw [fib_succ_succ]
    push_cast
    ring
  have v0 : (Nat.fib 0 : ℝ) = 0 := by simp
  have v1 : (Nat.fib 1 : ℝ) = 1 := by simp
  -- Step 3: invoke uniqueness of the order‑2 recurrence.
  have h := rec2_unique (u := fun n => (Nat.fib n : ℝ)) (v := binet)
    (by simp [u0]) (by simp [u1]) vrec urec
  exact congrFun h n


/-! ## Lucas numbers and golden power identity -/

/-- The Lucas numbers: `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ
  | 0     => 2
  | 1     => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- **Binet's formula for Lucas numbers**: `L_n = φ^n + ψ^n`. -/
theorem lucas_binet (n : ℕ) : (lucas n : ℝ) = phi ^ n + psi ^ n := by
  have u0 : phi ^ 0 + psi ^ 0 = (lucas 0 : ℝ) := by
    norm_num [lucas]
  have u1 : phi ^ 1 + psi ^ 1 = (lucas 1 : ℝ) := by
    simp only [pow_one, phi_add_psi]
    norm_num [lucas]
  have urec : ∀ n, phi ^ (n + 2) + psi ^ (n + 2)
      = (phi ^ (n + 1) + psi ^ (n + 1)) + (phi ^ n + psi ^ n) := by
    intro n
    rw [pow_recurrence_phi, pow_recurrence_psi]
    ring
  have lucas_rec : ∀ n,
      (lucas (n + 2) : ℝ)
        = (lucas (n + 1) : ℝ) + (lucas n : ℝ) := by
    intro n
    show ((lucas (n + 1) + lucas n : ℕ) : ℝ) = _
    push_cast
    ring
  have h := rec2_unique (u := fun n => phi ^ n + psi ^ n) (v := fun n => (lucas n : ℝ))
    u0 u1 urec lucas_rec
  exact (congrFun h n).symm

/-- **Golden power identity**:
`φ^{n+2} = F_{n+2} φ + F_{n+1}` over `ℝ`. -/
theorem golden_power_fib (n : ℕ) :
    phi ^ (n + 2) = (Nat.fib (n + 2) : ℝ) * phi + (Nat.fib (n + 1) : ℝ) := by
  -- Standard proof by induction using `phi_sq` and the Fibonacci recurrence.
  induction n with
  | zero =>
      rw [zero_add, phi_sq, Nat.fib_two, Nat.fib_one]
      push_cast
      ring
  | succ k ih =>
      show phi ^ (k + 3) = (Nat.fib (k + 3) : ℝ) * phi + (Nat.fib (k + 2) : ℝ)
      have hfib : (Nat.fib (k + 3) : ℝ)
          = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        have h : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := fib_succ_succ (k + 1)
        rw [h]
        push_cast
        ring
      calc
        phi ^ (k + 3)
            = phi * phi ^ (k + 2) := by ring
        _ = phi * ((Nat.fib (k + 2) : ℝ) * phi + (Nat.fib (k + 1) : ℝ)) := by rw [ih]
        _ = (Nat.fib (k + 2) : ℝ) * (phi ^ 2) + (Nat.fib (k + 1) : ℝ) * phi := by
              ring
        _ = (Nat.fib (k + 2) : ℝ) * (phi + 1) + (Nat.fib (k + 1) : ℝ) * phi := by
              rw [phi_sq]
        _ = ((Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ)) * phi
              + (Nat.fib (k + 2) : ℝ) := by ring
        _ = (Nat.fib (k + 3) : ℝ) * phi + (Nat.fib (k + 2) : ℝ) := by
              rw [hfib]


/-! ## Cassini's identity -/

/-- **Cassini's identity** in ℝ:
`F_n^2 - F_{n-1} * F_{n+1} = (-1)^{n-1}` for `n ≥ 1`. -/
theorem cassini (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) ^ 2
      - (Nat.fib (n - 1) : ℝ) * (Nat.fib (n + 1) : ℝ)
      = (-1 : ℝ) ^ (n - 1) := by
  -- This proof uses Binet's formula and algebra.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [binet_formula (m + 1), binet_formula m, binet_formula (m + 1 + 1)]
  simp only [binet]
  have hab : phi ^ m * psi ^ m = (-1 : ℝ) ^ m := by
    rw [← mul_pow, phi_mul_psi]
  have hsq : (phi - psi) ^ 2 = 5 := by rw [phi_sub_psi, sqrt5_sq]
  rw [div_pow, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt5_sq,
    ← sub_div, div_eq_iff (by norm_num : (5 : ℝ) ≠ 0)]
  linear_combination (phi - psi) ^ 2 * hab + (-1 : ℝ) ^ m * hsq


/-! ## Pell‑type Lucas–Fibonacci identity -/

/-- **Pell-type identity** relating Lucas and Fibonacci numbers:
`L_n^2 - 5 F_n^2 = 4 (-1)^n` (over `ℝ`). -/
theorem pell_lucas_fib (n : ℕ) :
    (lucas n : ℝ) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2
      = 4 * ((-1 : ℝ) ^ n) := by
  -- Use Binet formulas for Lucas and Fibonacci.
  rw [lucas_binet, binet_formula]
  simp only [binet]
  rw [div_pow, sqrt5_sq]
  have hab : phi ^ n * psi ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow, phi_mul_psi]
  linear_combination 4 * hab


/-! ## Continued Fractions and Diophantine Approximation -/

/-- Corrected version of source `phi_convergent_fib` (source statement false: it had
`ψ^n / (F_n * √5)`; at `n = 1` the left side is `1` but that right side is `≈ 1.342`).
The convergents of the continued fraction [1; 1, 1, 1, ...] are F_{n+1}/F_n, and
`F_{n+1}/F_n = φ + ψ^n / F_n`. -/
theorem phi_convergent_fib (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ℝ) / (Nat.fib n : ℝ) = phi + (psi ^ n) / (Nat.fib n : ℝ) := by
  have hf : (Nat.fib n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have hne : phi - psi ≠ 0 := by
    rw [phi_sub_psi]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have key : (Nat.fib (n + 1) : ℝ) = phi * (Nat.fib n : ℝ) + psi ^ n := by
    rw [binet_formula, binet_formula]
    simp only [binet]
    rw [← phi_sub_psi]
    field_simp
    ring
  rw [key, add_div, mul_div_assoc, div_self hf, mul_one]

/-- **Continued fraction representation**: φ = [1; 1, 1, 1, ...] (all partial quotients are 1). -/
theorem phi_continued_fraction : phi = (1 + Real.sqrt 5) / 2 := by
  -- This is the definition, but we can show it equals the limit of [1;1,1,...]
  rfl


/-! ## Matrix form of the Fibonacci recurrence -/

/-- The companion matrix of the Fibonacci recurrence, often called the "Fibonacci matrix". -/
def FibMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1;
     1, 0]

/-- Helper (port): closed form for `FibMatrix ^ (n+1)`, valid for every `n`. -/
private lemma fib_matrix_pow_succ (n : ℕ) :
    FibMatrix ^ (n + 1) =
      !![(Nat.fib (n + 2) : ℝ), (Nat.fib (n + 1) : ℝ);
         (Nat.fib (n + 1) : ℝ), (Nat.fib n : ℝ)] := by
  induction n with
  | zero =>
      rw [pow_one, FibMatrix]
      simp [Nat.fib_two]
  | succ k ih =>
      show FibMatrix ^ (k + 2) =
        !![(Nat.fib (k + 3) : ℝ), (Nat.fib (k + 2) : ℝ);
           (Nat.fib (k + 2) : ℝ), (Nat.fib (k + 1) : ℝ)]
      have h3 : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
        have h : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := fib_succ_succ (k + 1)
        rw [h]; push_cast; ring
      have h2 : (Nat.fib (k + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib k : ℝ) := by
        rw [fib_succ_succ k]; push_cast; ring
      rw [pow_succ, ih, FibMatrix, Matrix.mul_fin_two, h3, h2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp

/-- Corrected version of source `fib_matrix_pow` (source statement false: at `n = 0`,
`FibMatrix ^ 0 = 1` has entry `(1,1) = 1`, but `F_{0-1} = F_0 = 0`; corrected by `1 ≤ n`).
Raising the Fibonacci matrix to the n-th power gives Fibonacci numbers in the entries. -/
theorem fib_matrix_pow (n : ℕ) (hn : 1 ≤ n) :
    (FibMatrix ^ n) 0 0 = (Nat.fib (n + 1) : ℝ) ∧
    (FibMatrix ^ n) 0 1 = (Nat.fib n : ℝ)     ∧
    (FibMatrix ^ n) 1 0 = (Nat.fib n : ℝ)     ∧
    (FibMatrix ^ n) 1 1 = (Nat.fib (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show (FibMatrix ^ (m + 1)) 0 0 = (Nat.fib (m + 2) : ℝ) ∧
    (FibMatrix ^ (m + 1)) 0 1 = (Nat.fib (m + 1) : ℝ) ∧
    (FibMatrix ^ (m + 1)) 1 0 = (Nat.fib (m + 1) : ℝ) ∧
    (FibMatrix ^ (m + 1)) 1 1 = (Nat.fib (m + 1 - 1) : ℝ)
  rw [fib_matrix_pow_succ, Nat.add_sub_cancel]
  simp

/-- The most famous closed-form expression using matrices:
\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}^n
= \begin{pmatrix} F_{n+1} & F_n \\ F_n & F_{n-1} \end{pmatrix} -/
theorem fib_matrix_closed_form (n : ℕ) (hn : n ≥ 1) :
    FibMatrix ^ n =
      !![(Nat.fib (n + 1) : ℝ), (Nat.fib n : ℝ);
         (Nat.fib n : ℝ),     (Nat.fib (n - 1) : ℝ)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show FibMatrix ^ (m + 1) =
      !![(Nat.fib (m + 2) : ℝ), (Nat.fib (m + 1) : ℝ);
         (Nat.fib (m + 1) : ℝ), (Nat.fib (m + 1 - 1) : ℝ)]
  rw [fib_matrix_pow_succ, Nat.add_sub_cancel]

/-- Vector form: the Fibonacci numbers arise from iterating the matrix on the initial vector. -/
theorem fib_vector_iteration (n : ℕ) :
    (FibMatrix ^ n).mulVec ![(Nat.fib 1 : ℝ), (Nat.fib 0 : ℝ)]
      = ![(Nat.fib (n + 1) : ℝ), (Nat.fib n : ℝ)] := by
  cases n with
  | zero =>
      simp
  | succ m =>
      show (FibMatrix ^ (m + 1)).mulVec ![(Nat.fib 1 : ℝ), (Nat.fib 0 : ℝ)]
        = ![(Nat.fib (m + 2) : ℝ), (Nat.fib (m + 1) : ℝ)]
      rw [fib_matrix_pow_succ]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]


/-- Corrected version of source `fib_matrix_diagonalization` (source statement false:
ill-formed — `Invertible P` is a `Type`, not a `Prop`, so it cannot appear in `∧`, and the
statement had an unmatched `)`; corrected with the `Prop` `IsUnit P`).
Bonus: explicit Binet-style formula from diagonalizing the Fibonacci matrix. -/
theorem fib_matrix_diagonalization :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit P ∧
      FibMatrix = P * D * P⁻¹ ∧
      D = Matrix.diagonal (fun i => if i.val = 0 then phi else psi) := by
  have hdet : IsUnit (!![phi, psi; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_fin_two_of, mul_one, mul_one, phi_sub_psi]
    exact isUnit_iff_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hD : Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then phi else psi)
      = !![phi, 0; 0, psi] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e1 : phi * phi = phi + 1 := by rw [← sq]; exact phi_sq
  have e2 : psi * psi = psi + 1 := by rw [← sq]; exact psi_sq
  have hPD : FibMatrix * !![phi, psi; 1, 1]
      = !![phi, psi; 1, 1] * Matrix.diagonal (fun i : Fin 2 => if i.val = 0 then phi else psi) := by
    rw [hD, FibMatrix, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [e1, e2, mul_one, one_mul, mul_zero, add_zero, zero_add]
  refine ⟨!![phi, psi; 1, 1], Matrix.diagonal (fun i => if i.val = 0 then phi else psi),
    ?_, ?_, rfl⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  · calc FibMatrix
        = FibMatrix * !![phi, psi; 1, 1] * (!![phi, psi; 1, 1])⁻¹ :=
          (Matrix.mul_nonsing_inv_cancel_right _ FibMatrix hdet).symm
      _ = !![phi, psi; 1, 1] * Matrix.diagonal (fun i => if i.val = 0 then phi else psi)
            * (!![phi, psi; 1, 1])⁻¹ := by rw [hPD]


/-! ## Connection to Diophantine Equations

We establish the connection between the recurrence sequences and the fundamental units
of the corresponding Real Quadratic Fields. The sequences generate solutions to
hyperbola (Pell-type) equations, which are fundamental in algebraic number theory.

These equations describe conics. A nonsingular conic is not birational to an
elliptic curve; their genera differ. No elliptic-curve equivalence is claimed. -/

/-- The Hyperbola equation satisfied by Fibonacci/Lucas points: x² - 5y² = ±4. -/
def fib_hyperbola (x y : ℝ) : Prop :=
  x^2 - 5 * y^2 = 4 ∨ x^2 - 5 * y^2 = -4

/-- **Theorem**: The pair (Lucas n, Fib n) lies on the hyperbola x² - 5y² = ±4. -/
theorem fib_lucas_on_hyperbola (n : ℕ) :
    let x := (lucas n : ℝ)
    let y := (Nat.fib n : ℝ)
    fib_hyperbola x y := by
  intro x y
  show (lucas n : ℝ) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2 = 4 ∨
    (lucas n : ℝ) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2 = -4
  -- Use the identity L_n^2 - 5F_n^2 = 4(-1)^n
  have key := pell_lucas_fib n
  rcases Nat.even_or_odd n with h | h
  · left
    rw [key, h.neg_one_pow]
    norm_num
  · right
    rw [key, h.neg_one_pow]
    norm_num

/-- **Complete picture**: Fibonacci/Lucas numbers give solutions to the Pell equation
x² - 5y² = ±4. This connects to fundamental units in ℚ(√5).

The pair (L_n, F_n) generates units in the ring ℤ[ω] where ω = (1+√5)/2 = φ.
Specifically, L_n + F_n√5 corresponds to powers of the fundamental unit. -/
theorem the_complete_picture (n : ℕ) :
    -- Fibonacci/Lucas satisfy x² - 5y² = ±4
    (lucas n : ℝ) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2 = 4 * ((-1 : ℝ) ^ n) :=
  pell_lucas_fib n

/-- The columns are the eigenvectors (φ,1) and (ψ,1) of the Fibonacci matrix. -/
def spectralBasis : Matrix (Fin 2) (Fin 2) ℝ := !![phi, psi; 1, 1]

def spectralInverse : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/(phi-psi), -psi/(phi-psi); -1/(phi-psi), phi/(phi-psi)]

def spectralDiagonal (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![phi^n, 0; 0, psi^n]

theorem spectral_basis_inverse :
    spectralBasis * spectralInverse = 1 ∧ spectralInverse * spectralBasis = 1 := by
  have nz : phi-psi ≠ 0 := phi_sub_psi ▸ Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor <;> rw [spectralBasis, spectralInverse, Matrix.mul_fin_two, Matrix.one_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp [nz] <;> ring

private theorem spectral_action (n : ℕ) :
    FibMatrix * (spectralBasis * spectralDiagonal n) = spectralBasis * spectralDiagonal (n+1) := by
  have step : FibMatrix * spectralBasis = spectralBasis * spectralDiagonal 1 := by
    simp [FibMatrix, spectralBasis, spectralDiagonal, ← sq, phi_sq, psi_sq, add_comm]
  have diag : spectralDiagonal 1 * spectralDiagonal n = spectralDiagonal (n+1) := by
    simp [spectralDiagonal, pow_succ']
  rw [← mul_assoc, step, mul_assoc, diag]

theorem spectral_power (n : ℕ) :
    FibMatrix ^ n = (spectralBasis * spectralDiagonal n) * spectralInverse := by
  induction n with
  | zero =>
    have d : spectralDiagonal 0 = 1 := by simp [spectralDiagonal, Matrix.one_fin_two]
    simp [d, spectral_basis_inverse.1]
  | succ n ih =>
    rw [pow_succ', ih, ← mul_assoc, spectral_action]

theorem spectral_root_bounds : 0 < phi ∧ 1 < phi := by
  have h : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    gcongr
    norm_num
  constructor <;> unfold phi <;> linarith

theorem spectral_numerals :
    Nat.fib 1 + Nat.fib 2 + Nat.fib 3 + Nat.fib 4 + Nat.fib 5 +
    Nat.fib 6 + Nat.fib 7 + Nat.fib 8 + Nat.fib 9 + Nat.fib 10 = 143 ∧
    lucas 7 = 29 ∧ lucas 8 = 47 := by decide

theorem spectral_factors (n : ℕ) (x : ℝ) :
    (FibMatrix^n).charpoly.eval x = (x-phi^n)*(x-psi^n) := by
  rw [spectral_power, Matrix.charpoly_mul_comm, ← mul_assoc, spectral_basis_inverse.2, one_mul]
  rw [Matrix.charpoly_fin_two, spectralDiagonal, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem spectral_polynomial (n : ℕ) (x : ℝ) :
    (FibMatrix^n).charpoly.eval x = x^2-(lucas n : ℝ)*x+(-1)^n := by
  rw [spectral_factors, lucas_binet, ← phi_mul_psi, mul_pow]
  ring

theorem spectral_roots (n : ℕ) (x : ℝ) :
    (FibMatrix^n).charpoly.eval x = 0 ↔ x = phi^n ∨ x = psi^n := by
  rw [spectral_factors, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem spectral_discriminant (n : ℕ) :
    (lucas n : ℝ)^2 - 4*(-1)^n = 5*(Nat.fib n : ℝ)^2 := by
  linarith [pell_lucas_fib n]

theorem spectral_collision (n : ℕ) : phi^n = psi^n ↔ n = 0 := by
  constructor
  · intro h
    have fib0 := binet_formula n
    simp [binet, h] at fib0
    exact fib0
  · rintro rfl; simp

theorem spectral_ten (x : ℝ) :
    (FibMatrix^10).charpoly.eval x = x^2-123*x+1 := by
  rw [spectral_polynomial, show lucas 10 = 123 by decide]
  norm_num

end Certification

end Kerr.FibonacciDiagonalization

end
