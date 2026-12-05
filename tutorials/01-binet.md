# 1. Why Binet's formula works

[Course index](README.md) · [Previous](00-running.md) · [Next](02-cassini-pell.md)

Define
```text
F₀ = 0,  F₁ = 1,  Fₙ₊₂ = Fₙ₊₁ + Fₙ
φ = (1 + √5)/2,  ψ = (1 − √5)/2
```
We want to prove, for every natural number n,
```text
Fₙ = (φⁿ − ψⁿ)/√5
```
Computing the first hundred values would test examples. A proof for every n needs an argument that continues indefinitely.

## The solution: compare recurrences

Both roots satisfy r²=r+1. Multiplying by rⁿ gives
```text
rⁿ⁺² = rⁿ⁺¹ + rⁿ
```
Consequently the sequence Bₙ = (φⁿ − ψⁿ)/√5 obeys the Fibonacci recurrence. Its first values are B₀=0 and B₁=1, because φ−ψ=√5 and √5≠0.

Now use uniqueness: two sequences with the same first two values and the same second-order recurrence agree everywhere. The induction proves two adjacent equalities at once. If uₙ=vₙ and uₙ₊₁=vₙ₊₁, the recurrence gives uₙ₊₂=vₙ₊₂. This is the entire mechanism behind Binet's formula.

## Read the actual proofs

- [Lean: `binet_formula`](../Lean/Fibonacci_Diagonalization.lean) names the initial-value facts `u0`, `u1`, proves the candidate recurrence `urec`, and applies `rec2_unique`.
- [Rocq: `binet_formula`](../Coq/Fibonacci_Diagonalization.v) uses strong induction (`lt_wf_ind`). At n+2 it can invoke both smaller cases, then rewrite the two recurrences.
- [Isabelle: `binet_formula`](../Isabelle/Certification.thy) applies `rec_two_unique`, leaving four explicit obligations: two initial values and two recurrence laws.

- HOL Light first proves the equality after multiplication by $\sqrt5$, using induction over two consecutive indices. Its positivity proof then justifies division. [HOL Light source](../HOLLight/phi_spectral.ml)

These are different formal presentations of the same mathematical reasoning. `rw` in Lean and `rewrite` in Rocq replace an expression using an equality. Isabelle's `rule` applies a theorem and turns its assumptions into goals. None of these commands guesses the closed formula for us.

The sequence values begin as natural numbers, while φ and ψ are real. The casts `(Nat.fib n : ℝ)`, `fib_R n` and `real (fib n)` make that change of number system explicit. A cast is not a floating-point approximation.

## Exercise: derive Lucas's formula

Lucas numbers satisfy L₀=2, L₁=1 and the same recurrence. Which expression in φⁿ and ψⁿ has those first two values?

<details>
<summary>Worked solution</summary>

Take Cₙ = φⁿ + ψⁿ. Then C₀=2 and C₁=φ+ψ=1. Adding the two power recurrences proves Cₙ₊₂=Cₙ₊₁+Cₙ. The same uniqueness argument proves
```text
Lₙ = φⁿ + ψⁿ
```

The checked declarations are Lean `lucas_binet`, Rocq `lucas_binet_formula`, Isabelle `lucas_binet`, and HOL Light `LUCAS_BINET`.

</details>

## The characteristic polynomial of every matrix power

Write $Q=\begin{pmatrix}1&1\\1&0\end{pmatrix}$. For either root $r$ of $r^2=r+1$, multiplication by $Q$ sends the column $(r,1)$ to $(r+1,r)=r(r,1)$. Putting the two columns side by side gives a basis and its inverse,

$$
 P=\begin{pmatrix}\varphi&\psi\\1&1\end{pmatrix},\qquad
 P^{-1}=\frac1{\varphi-\psi}\begin{pmatrix}1&-\psi\\-1&\varphi\end{pmatrix}.
$$

Both inverse products are the identity because $\varphi-\psi=\sqrt5\ne0$. In this basis, $Q^n$ is diagonal with entries $\varphi^n$ and $\psi^n$, including when $n=0$. The characteristic polynomial therefore satisfies

$$
\det(xI-Q^n)=(x-\varphi^n)(x-\psi^n)
=x^2-L_nx+(-1)^n.
$$

The linear coefficient follows from Lucas’s Binet formula, and the constant term from $\varphi\psi=-1$. Its discriminant is $L_n^2-4(-1)^n=5F_n^2$. At exponent zero the polynomial is $(x-1)^2$. Every positive exponent has two distinct real roots.

At exponent ten the matrix is $\begin{pmatrix}89&55\\55&34\end{pmatrix}$. Its trace is $123$ and its determinant is $89\cdot34-55^2=1$, giving $x^2-123x+1$. All four proof assistants check this polynomial for every real $x$. [Side-by-side proofs](../library/THEOREMS.md#fibonacci)

Run the four complete files from the repository root.

```sh
python3 verify.py --example fibonacci --systems lean4 coq isabelle hol_light --output verification-output/fibonacci
```
