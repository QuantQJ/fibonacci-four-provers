# 5. Generalize the Fibonacci proof pattern

[Course index](README.md) · [Previous](04-pell-composition.md) · [Next](06-extending.md)

Fibonacci used coefficients 1 and 1. The same uniqueness argument works for arbitrary fixed real coefficients P,Q:
```text
uₙ₊₂ = P uₙ₊₁ + Q uₙ
```
Suppose u and v both satisfy this recurrence and agree at 0 and 1. Prove uₙ=vₙ for every n.

## The solution: strengthen the induction

Ordinary induction on the single equality leaves you short of a previous value. Instead prove
```text
uₙ = vₙ  and  uₙ₊₁ = vₙ₊₁
```

At zero these are the supplied initial conditions. For the next pair, the first equality is already the second equality of the induction hypothesis. For the new second equality, substitute the recurrence and both previous equalities:
```text
uₙ₊₂ = P uₙ₊₁ + Q uₙ = P vₙ₊₁ + Q vₙ = vₙ₊₂
```
Project the first equality to obtain the requested result.

The theorem `recurrence_unique` performs this proof in [Lean](../library/recurrence/Lean/Example.lean), [Rocq](../library/recurrence/Rocq/Example.v), [Isabelle](../library/recurrence/Isabelle/Example.thy), and [HOL Light](../library/recurrence/HOLLight/Example.ml). Lean's `n+2`, Rocq's `S (S n)`, and Isabelle's `Suc (Suc n)` denote the same natural-number index.

The sign convention here is **plus Q**, so a source using P uₙ₊₁ − Q uₙ must map its Q to our −Q. This is a specification detail to check during translation.

## Exercise 1: zero initial values

If u₀=u₁=0, prove uₙ=0 for all n.

<details>
<summary>Worked solution</summary>

Compare u with the constant zero sequence v. It has the same first values and satisfies the recurrence since P·0+Q·0=0. Apply uniqueness. The checked solution is `zero_initial`.

</details>

## Exercise 2: scale a solution

If u satisfies the recurrence and c is a real constant, prove that c·u also satisfies it.

<details>
<summary>Worked solution</summary>

Multiply the recurrence by c and distribute:
```text
c uₙ₊₂ = c(P uₙ₊₁ + Q uₙ) = P(c uₙ₊₁) + Q(c uₙ)
```
The source theorem `scaled_solution` rewrites the recurrence and performs ring algebra. No initial conditions are needed for this preservation statement.

</details>

```sh
python3 verify.py --example recurrence --systems lean4 coq isabelle hol_light --output verification-output/recurrence
```
