# 2. Cassini and Pell–Lucas, explained

[Course index](README.md) · [Previous](01-binet.md) · [Next](03-strip.md)

## Cassini: an expression that changes sign

Use the form
```text
Dₙ = Fₙ₊₂ Fₙ − Fₙ₊₁²
```
At n=0, D₀=−1. Put a=Fₙ and b=Fₙ₊₁. Then Fₙ₊₂=a+b and Fₙ₊₃=a+2b. Thus
```text
Dₙ = a² + ab − b²
Dₙ₊₁ = (a + 2b)b − (a + b)² = −Dₙ
```
Starting from −1 and reversing sign each time proves Dₙ = (−1)ⁿ⁺¹.

[Isabelle's `cassini_step`](../Isabelle/Certification.thy) isolates precisely this algebra. The induction theorem then supplies the recurrence equations and the previous case. Separating a small polynomial calculation from the sequence argument makes the proof easier to inspect and reuse.

Lean's checked proof takes another route: substitute Binet's formula and simplify using φψ = −1. Its displayed identity is
```text
Fₘ² − Fₘ₋₁ Fₘ₊₁ = (−1)ᵐ⁻¹,  m ≥ 1
```
To compare it with Rocq/Isabelle, set m=n+1 and negate both sides. This index and sign conversion is part of comparing statements; identical theorem names would not establish it.

The hypothesis m≥1 also matters. Natural-number subtraction truncates at zero, so blindly substituting m=0 would change the meaning of the expression.

## Pell–Lucas: a difference of squares

Binet supplies
```text
Lₙ = φⁿ + ψⁿ,  √5 Fₙ = φⁿ − ψⁿ
```
Let a=φⁿ and b=ψⁿ. The elementary identity
```text
(a + b)² − (a − b)² = 4ab
```
now yields
```text
Lₙ² − 5Fₙ² = 4φⁿψⁿ = 4(φψ)ⁿ = 4(−1)ⁿ
```

[Lean `pell_lucas_fib`](../Lean/Fibonacci_Diagonalization.lean) rewrites both Binet formulas, proves the product-of-powers fact, and closes with polynomial arithmetic. [Rocq `pell_lucas_identity`](../Coq/Fibonacci_Diagonalization.v), [Isabelle `pell_lucas_identity`](../Isabelle/Certification.thy) and [HOL Light `CORE_PELL_LUCAS`](../HOLLight/phi_spectral.ml) establish the corresponding identity. These files state it over reals after casting the integer-valued sequences.

## Exercise: check the signs by hand

At n=3, F₃=2 and L₃=4. At n=4, F₄=3 and L₄=7. Compute Lₙ²−5Fₙ² in both cases.

<details>
<summary>Worked solution</summary>

For n=3: 16−20=−4, matching 4(−1)³.
For n=4: 49−45=4, matching 4(−1)⁴.

These numerical checks help catch indexing mistakes. The universal theorem comes from the algebraic proof above, not from the two examples.

</details>

Run the same Fibonacci suite as in lesson 1. The [coverage table](../COVERAGE.md) identifies all declarations and the foundational dependencies.
