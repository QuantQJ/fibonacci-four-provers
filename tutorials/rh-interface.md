# Translating the RH criterion in layers

[Course index](README.md) · [Source and dependency status](../library/rh-interface/README.md)

The target says RH is equivalent to nonnegativity of a specified Gaussian zero trace at every admissible scale and centre. A direct translation would require the zero definitions, complex analysis, infinite sums and the explicit formula. We can check the argument in layers while keeping those dependencies visible.

## The coordinate step

Write a zero as ρ = σ + iγ. Its ordinate is

```text
t = −i(ρ − 1/2) = γ + i(1/2 − σ).
```

Therefore Im(t)=0 exactly when σ=1/2. `ordinate_reduction` checks the direction used in the final RH assembly. Its coordinate identity is an explicit input in the portable files. The reference Lean application supplies the actual complex identity from the existing project.

## Assemble the two directions

Let T(b,a) be the real part of the Gaussian trace. Define heat positivity using every b with 0 < b ≤ 1 and every real a.

The forward direction takes the analytic input that the critical-line condition makes T nonnegative. For the reverse direction, analytic detection says that positivity makes every enumerated ordinate real. Enumeration supplies an index for each nontrivial zero. Substitute that index into the detection result, then apply the coordinate step. This proves the conditional equivalence.

This is `heat_criterion` in [Lean](../library/rh-interface/Lean/Example.lean), [Rocq](../library/rh-interface/Rocq/Example.v), and [Isabelle](../library/rh-interface/Isabelle/Example.thy). Inspect its arguments: `detect` and `forward` are mathematical hypotheses, not completed analytic proofs in the new systems.

## A piece from inside the hard direction

For a proposed off-line ordinate, the Gaussian growth exponent uses

```text
v(α) = β² − (γ − α)².
```

Shift the centre by δ and expand the square:

```text
v(α + δ) = v(α) + 2δ(γ − α) − δ².
```

`shifted_height` proves this polynomial identity in all three systems. The original proof uses the shift to separate a dominant group of terms. The identity alone does not establish that separation.

At the end of the analytic argument, normalized estimates have the form

```text
m ≥ 1,  E > 0,  q < 1,  mE ≤ qE.
```

Dividing the last inequality by E gives m≤q, contradicting 1≤m and q<1. `dominant_contradiction` checks this exact scalar step. In the original proof E is a positive exponential, m is the size of a nonempty group, and q is a normalized error bound. Proving q<1 is part of the remaining analysis.

## Exercise: why strictness matters

Can q<1 be replaced with q≤1?

<details>
<summary>Solution</summary>

No. Set m=E=q=1. All the weakened hypotheses hold and there is no contradiction. The strict tail estimate is essential. This identifies a real obligation for the analytic translation rather than hiding it behind an interface.

</details>

## Transfer to the arithmetic expression

If A(b,a)=T(b,a) throughout the same domain, then their positivity conditions agree. `arithmetic_transfer` substitutes this equality in both directions. The original Lean application supplies the Gaussian explicit formula. Rocq and Isabelle still receive that equality as a hypothesis.

Run the portable layer with:

```sh
python3 verify.py --example rh-interface --output verification-output/rh-interface
```

A pass means the listed conditional implications and scalar identities are checked. It does not mean RH, its positivity condition, or the full independent analytic equivalence has been proved by the other systems.
