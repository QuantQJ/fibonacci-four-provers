# 3. From symmetry to a strip

[Course index](README.md) · [Previous](02-cassini-pell.md) · [Next](04-pell-composition.md)

This example came from the downloaded quasi-RH files. We extract a short geometric implication that makes sense independently of the analytic machinery.

Let Z(x) mean “x is one of the real coordinates under study.” Assume:

1. Reflection: Z(x) implies Z(1−x).
2. Upper bound: Z(x) implies x≤b.

If Z(x), apply the upper bound to the reflected member: 1−x≤b. Rearranging gives x≥1−b. Together:
```text
1 − b ≤ x ≤ b
```

## Follow the same solution in four languages

The complete files are [Lean](../library/strip/Lean/Example.lean), [Rocq](../library/strip/Rocq/Example.v), [Isabelle](../library/strip/Isabelle/Example.thy), and [HOL Light](../library/strip/HOLLight/Example.ml).

In Lean's `reflected_strip`, `symm x hx` proves membership of 1−x. `upper (1-x) ...` gives its upper bound. `linarith` checks the linear arithmetic rearrangement. `constructor` separates the two inequalities that form the conclusion.

Rocq's `pose proof` puts the same two inequalities into the context. `split; lra` separates the conjunction and solves each linear-arithmetic obligation.

Isabelle writes the supplied facts as `upper[OF symm[OF hx]]` and `upper[OF hx]`, then invokes `linarith`. Its `bool` type is the type of propositions in HOL; it does not mean the predicate was numerically sampled.

HOL Light uses reflection to apply the upper bound at both points. Its real arithmetic tactic proves the resulting bounds on the distance from one half.

### Complete Lean proof of the first step

This declaration is copied verbatim from the checked source; it belongs inside the file importing Mathlib.

```lean
theorem reflected_strip (Z : ℝ → Prop) (b : ℝ)
    (symm : ∀ x, Z x → Z (1 - x))
    (upper : ∀ x, Z x → x ≤ b) (x : ℝ) (hx : Z x) :
    1 - b ≤ x ∧ x ≤ b := by
  constructor
  · have := upper (1 - x) (symm x hx); linarith
  · exact upper x hx
```

Read `Z : ℝ → Prop` as a property of real numbers, `hx : Z x` as evidence that x has the property, and `∧` as “and.” The two bullets provide the two parts of the conclusion.

## Specialize to 7/8

Substitute b=7/8:
```text
1/8 ≤ x ≤ 7/8
−3/8 ≤ 1/2 − x ≤ 3/8
```
The last pair is precisely |1/2 − x| ≤ 3/8. Since 3/8<2/5, we also get the strict bound |1/2−x|<2/5. The theorem `quasi_strip` checks this chain in all four systems.

The expression `1−δ²` takes values 3/4 at δ=1/2 and 21/25 at δ=2/5. `decay_improvement` checks that arithmetic comparison. This calculation alone does not prove an analytic decay estimate; its use in such an estimate belongs to the original analytic argument.

## Solved extension: use an arbitrary bound

Prove
```text
|1/2 − x| ≤ b − 1/2
```

<details>
<summary>Worked solution</summary>

From x≤b, obtain 1/2−x≥−(b−1/2). From x≥1−b, obtain 1/2−x≤b−1/2. These are the two sides of the absolute-value bound.

This is `centered_strip` in all four source files. It does not need a separate b≥1/2 hypothesis: the existing assumptions and a member x already imply it. If b<1/2, those assumptions permit no such member.

With b=3/4 the bound becomes 1/4. `three_quarters_strip` is the checked specialization. This is a conditional exercise, not a new zero-free region for zeta.

</details>

## Check the limits of the statement

`off_line_example` verifies that the set {1/8,7/8} is reflection-invariant and bounded above by 7/8, while 7/8≠1/2. Therefore the abstract assumptions do not force every member onto the critical line. This example makes no claim that either endpoint is an actual zeta zero.

The prior local experiment also instantiated this argument in Lean with actual nontrivial zeta zeros and the downloaded quasi-RH theorem. That analytic dependency is not required for this portable lesson and has not been translated into Rocq or Isabelle. See [provenance](../library/PROVENANCE.md).

```sh
python3 verify.py --example strip --systems lean4 coq isabelle hol_light --output verification-output/strip
```
